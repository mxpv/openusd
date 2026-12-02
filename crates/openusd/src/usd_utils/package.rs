//! USDZ packaging (C++ `UsdUtilsCreateNewUsdzPackage`): the files
//! [`discover`] finds, each given one entry, rewritten to reach each other
//! there, and written out.

use std::any::Any;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::io::{Cursor, Read, Seek, Write};
use std::path::Path;
use std::sync::Arc;

use super::discover::{Content, Discover, Discovery, Placement, Root, Source, Use, discover};
use super::walk::{AssetKinds, Visit, apply_edits, visit_asset_paths};
use crate::sdf::{self, AbstractData};
use crate::tf::par::*;
use crate::usd::Stage;
use crate::{Error, Result, ar, pcp, sdf::usdz, tf};

/// Writes `root` and everything it depends on into a new USDZ package at
/// `usdz_file_path`, as C++ `UsdUtilsCreateNewUsdzPackage` does. Returns the
/// layer dependencies that did not resolve and the external dependencies
/// that could not be placed, which were left out, as C++ warns about them.
///
/// The dependencies are the ones [`all_dependencies`] walks, plus
/// deleted reference and payload items, so a delete still matches its target
/// once both are packaged. Layers keep their file format and are read as
/// [`all_dependencies`] reads them, unsaved edits included.
///
/// `root` may be a layer `stage` does not hold, such as one a stage was
/// flattened into, which is packaged from memory. C++ resolves the root's
/// asset path before it opens the layer. There an in-memory root has to be
/// exported to a file first.
///
/// The root layer is the package's first entry, named `first_layer_name` or
/// the file name of the location the root was read from; an anonymous root
/// has none and needs `first_layer_name`. Either way the name must be a
/// native layer's (`.usd`, `.usda` or `.usdc`) for the package to open at it.
///
/// A dependency authored as a `./` or `../` path that stays inside the
/// package keeps its path and its place relative to the root. Any other (an
/// absolute path, a search path, or one leading out of the package) moves
/// into a numbered directory per source directory (`0/`, `1/`, ...) and its
/// authored path is rewritten to reach it. Each source is stored once: a
/// later path to it, from wherever it is authored, is rewritten to the entry
/// it already has. That keeps a reference deleted in one layer matching the
/// one another layer adds.
///
/// The [external dependencies](sdf::Layer::external_dependencies) of a
/// layer, such as the documents a `.mtlx` layer includes, are stored beside
/// its entry where they lie beside its file, as C++
/// `UsdUtils_AssetLocalizationPackage` stores them, since the layer reaches
/// them there, in a rebuilt package too. One the package holding the layer
/// holds is in place already. One elsewhere, one that does not open, one
/// whose entry holds another file, and those of a layer read from inside a
/// package that lie outside it, are left out.
///
/// A `.usdz` dependency is stored whole, as a package nested in the new one.
/// The layers in it that `stage` holds, at any depth of nesting, are
/// re-serialized from memory so their unsaved edits are packaged too, and
/// whatever they name outside their package is packaged into it the same
/// way, since nothing inside a package can reach outside it. A root that is
/// itself inside a package is repackaged from the entries the walk reaches.
///
/// A missing non-layer asset fails the package, as in C++, before anything is
/// written. The package is written beside its destination and moved there
/// once complete. A source read along the way, the destination itself
/// included, stays intact until then.
///
/// [`all_dependencies`]: super::all_dependencies
pub fn create_usdz_package<'a>(
    stage: &Stage,
    root: impl Into<Root<'a>>,
    usdz_file_path: impl AsRef<Path>,
    first_layer_name: Option<&str>,
) -> Result<Vec<String>> {
    let graph = stage.layer_view()?;
    let policy = Discover {
        inactive: true,
        open_packages: false,
    };
    let discovery = discover(&graph, root.into(), policy)?;
    let mut skipped = Vec::new();
    for (identifier, kind) in &discovery.unresolved {
        if *kind == super::walk::AssetKind::Asset {
            return Err(Error::UnresolvedAsset(identifier.clone()));
        }
        skipped.push(identifier.clone());
    }
    let name = if let Some(name) = first_layer_name {
        name.to_owned()
    } else {
        let root = &discovery.sources[0];
        let location = root
            .content
            .location()
            .ok_or_else(|| usdz::ArchiveError::InvalidEntryName {
                name: String::new(),
                reason: "is missing: a root read from nowhere needs first_layer_name to name the package's default layer",
            })?;
        let resolver = graph.layer_registry().resolver();
        entry_name(with_extension(
            ar::file_name_of(location, ar::split_file_name(location).1).into_owned(),
            &resolver.extension(location),
        ))
    };
    if !usdz::is_layer_name(&name) {
        return Err(usdz::ArchiveError::InvalidEntryName {
            name,
            reason: "must name a native USD layer (.usd, .usda or .usdc) to be the package's default layer",
        }
        .into());
    }
    if !ar::is_entry_path(&name) {
        return Err(usdz::ArchiveError::InvalidEntryName {
            name,
            reason: "has brackets a package path would read as its own",
        }
        .into());
    }
    let resolver = graph.layer_registry().resolver();
    let entries = assign_entries(resolver, &discovery, &name, HashSet::new());
    let external = external_entries(resolver, &discovery, &entries, None, &HashSet::new(), &mut skipped);

    let mut temp = tf::SafeOutputFile::create(usdz_file_path.as_ref())?;
    let mut archive = usdz::ArchiveWriter::new(temp.file());
    write_entries(&graph, &discovery, &entries, &mut archive, &mut skipped)?;
    for (entry, bytes) in external {
        archive.add_layer(&entry, &bytes)?;
    }
    archive.finish()?;
    temp.persist()?;
    Ok(skipped)
}

/// Where a scope's sources are stored: one entry per source, and the entries
/// a tile shared between sets takes again under each later set's name.
struct Entries {
    /// By source index.
    by_source: Vec<String>,
    /// A tile stored again, by source index, under another set's name.
    again: Vec<(usize, String)>,
}

/// The entry each source of a scope is stored at, by source index: the root
/// at `first_name`, an existing entry of a package at its own name. A named
/// source keeps the place the layer that first named it reaches by a `./` or
/// `../` path, when that entry is still free; any other moves into the
/// numbered directory of its source directory. A set of tiles is free only
/// where every tile's name under it is, and moves as a whole; it places every
/// tile of its own, a tile placed before it on its own moved under it, and a
/// tile found through it takes the name the set's entry gives its number. A
/// tile a set has placed stays there; a later set sharing it stores it again
/// under its own name. `reserved` holds the entry names already in use, every
/// entry of a package being rebuilt. `resolver` reads the extensions moved
/// entries keep.
fn assign_entries(
    resolver: &dyn ar::Resolver,
    discovery: &Discovery<'_>,
    first_name: &str,
    reserved: HashSet<String>,
) -> Entries {
    let mut entries: Vec<String> = Vec::with_capacity(discovery.sources.len());
    let mut again = Vec::new();
    let mut taken = reserved;
    let mut directories = HashMap::new();
    // The tiles a set has placed, by source index.
    let mut pinned = HashSet::new();
    for source in &discovery.sources {
        let free = |entry: &str| free(source, entry, &entries, &taken);
        let entry = match &source.placement {
            Placement::Root => first_name.to_owned(),
            Placement::Entry(name) => name.clone(),
            Placement::Named { by, path } => kept_entry(&entries[*by], path)
                .map(|entry| with_extension(entry, &resolver.extension(located(source))))
                .filter(|entry| ar::is_entry_path(entry) && free(entry))
                .unwrap_or_else(|| moved_entry(&mut directories, moved_name(resolver, source), free)),
            Placement::Tile { of, number } => ar::UdimPath::parse(&entries[*of])
                .expect("a set's entry keeps its pattern")
                .tile(*number),
        };
        if let Content::Tiles(tiles) = &source.content
            && let Some(set) = ar::UdimPath::parse(&entry)
        {
            for (number, tile) in tiles {
                let name = set.tile(*number);
                match entries.get_mut(*tile) {
                    Some(assigned) if *assigned == name => {}
                    Some(_)
                        if pinned.contains(tile)
                            || matches!(discovery.sources[*tile].placement, Placement::Entry(_)) =>
                    {
                        again.push((*tile, name.clone()));
                    }
                    Some(assigned) => *assigned = name.clone(),
                    None => {}
                }
                pinned.insert(*tile);
                taken.insert(name);
            }
        }
        taken.insert(entry.clone());
        entries.push(entry);
    }
    Entries {
        by_source: entries,
        again,
    }
}

/// The entry and bytes of each external dependency of a layer a scope
/// stores (C++ `_AddExternalAssetDependenciesToPackage`): its path from the
/// layer's directory, taken from the layer's entry. In the scope of the
/// package at `package`, a dependency inside that package is in place
/// already. `reserved` holds the names of the entries the package has. A
/// dependency that lies elsewhere, that of a layer read from inside a
/// package, one whose entry would be no entry name, one whose entry holds
/// another file, and one that does not open, are pushed onto `skipped`. One
/// whose entry holds it already is stored there once.
fn external_entries(
    resolver: &dyn ar::Resolver,
    discovery: &Discovery<'_>,
    entries: &Entries,
    package: Option<&str>,
    reserved: &HashSet<String>,
    skipped: &mut Vec<String>,
) -> Vec<(String, Vec<u8>)> {
    // What each entry holds, by location; an entry the package has holds
    // none the walk knows.
    let mut stored: HashMap<Cow<'_, str>, &str> = reserved
        .iter()
        .map(|entry| (Cow::Borrowed(entry.as_str()), ""))
        .collect();
    for (source, entry) in discovery.sources.iter().zip(&entries.by_source) {
        stored.insert(Cow::Borrowed(entry), located(source));
    }
    for (index, entry) in &entries.again {
        stored.insert(Cow::Borrowed(entry), located(&discovery.sources[*index]));
    }
    let mut external = Vec::new();
    for (source, entry) in discovery.sources.iter().zip(&entries.by_source) {
        let Content::Layer { layer, .. } = &source.content else {
            continue;
        };
        let directory = layer
            .resolved_path()
            .filter(|path| !ar::is_package_relative_path(path))
            .and_then(|path| Path::new(path).parent());
        for dependency in layer.external_dependencies() {
            if within(dependency, package) {
                continue;
            }
            let target = directory
                .and_then(|directory| Path::new(dependency.as_str()).strip_prefix(directory).ok())
                .and_then(|relative| ar::join_within_package(ar::packaged_parent(entry), &relative.to_string_lossy()))
                .filter(|target| ar::is_entry_path(target));
            let placed = target.filter(|target| match stored.get(target.as_str()) {
                Some(&held) => held == dependency.as_str(),
                None => true,
            });
            let Some(target) = placed else {
                skipped.push(dependency.to_string());
                continue;
            };
            if stored.contains_key(target.as_str()) {
                continue;
            }
            let Ok(bytes) = read_asset(resolver, dependency) else {
                skipped.push(dependency.to_string());
                continue;
            };
            stored.insert(Cow::Owned(target.clone()), dependency.as_str());
            external.push((target, bytes));
        }
    }
    external
}

/// Whether `entry` is free for `source`, given the `entries` assigned so far
/// and the names `taken`: for a set of tiles, each tile's name under the
/// entry is unused, or is the entry its tile already has.
fn free(source: &Source<'_>, entry: &str, entries: &[String], taken: &HashSet<String>) -> bool {
    match &source.content {
        Content::Tiles(tiles) => ar::UdimPath::parse(entry).is_some_and(|set| {
            tiles.iter().all(|(number, tile)| {
                let name = set.tile(*number);
                entries.get(*tile).is_some_and(|assigned| *assigned == name) || !taken.contains(&name)
            })
        }),
        _ => !taken.contains(entry),
    }
}

/// The directory a moved source is numbered by and the name it keeps,
/// spelled with `/` as every entry is: the split before its file name, or
/// for a set of tiles before the pattern's directory, which keeps a pattern
/// in a directory with the name. For a source inside a package, the split and
/// the name fall within its innermost packaged path. The name ends in the
/// extension `resolver` reads in the source's location, which tells the
/// entry's format where the package is read, and is an [`entry_name`].
fn moved_name<'s>(resolver: &dyn ar::Resolver, source: &'s Source<'_>) -> (&'s str, String) {
    let identifier = source.identifier.as_str();
    let span = ar::innermost_span(identifier);
    let before = match &source.content {
        Content::Tiles(_) => {
            ar::UdimPath::parse(&identifier[span.clone()]).map_or(span.end, |set| span.start + set.prefix().len())
        }
        _ => span.end,
    };
    let (directory, _) = ar::split_file_name(&identifier[span.start..before]);
    let split = span.start + directory.len();
    let name = ar::file_name_of(identifier, &identifier[split..span.end]).replace('\\', "/");
    (
        &identifier[..split],
        entry_name(with_extension(name, &resolver.extension(located(source)))),
    )
}

/// `name`, with its brackets replaced with `_` where a package path would
/// read them as its own ([`ar::is_entry_path`]): `texture[1]` is
/// `texture_1_`.
fn entry_name(name: String) -> String {
    if ar::is_entry_path(&name) {
        return name;
    }
    name.replace(['[', ']'], "_")
}

/// Where `source` was read from, or its identifier for one read from
/// nowhere: the spelling whose extension tells its format.
fn located<'s>(source: &'s Source<'_>) -> &'s str {
    source.content.location().unwrap_or(&source.identifier)
}

/// `name` ending in `.extension`: cut after the extension where it appears
/// in the name (`scene.usdz?rev=2` gives `scene.usdz`), else added. A name
/// already ending in it, or no extension, keeps the name.
fn with_extension(name: String, extension: &str) -> String {
    let dotted = format!(".{extension}");
    if extension.is_empty() || name.to_ascii_lowercase().ends_with(&dotted.to_ascii_lowercase()) {
        return name;
    }
    if let Some(at) = name.to_ascii_lowercase().rfind(&dotted.to_ascii_lowercase()) {
        return name[..at + dotted.len()].to_owned();
    }
    let mut name = name;
    name.push_str(&dotted);
    name
}

/// The entry a moved source takes: its `name` in the numbered directory of
/// its source `directory`, `directories` numbering them in the order they
/// first move, bumped past any `free` refuses.
fn moved_entry(
    directories: &mut HashMap<String, usize>,
    (directory, name): (&str, String),
    free: impl Fn(&str) -> bool,
) -> String {
    let next = directories.len();
    let mut number = *directories.entry(directory.to_owned()).or_insert(next);
    let mut entry = format!("{number}/{name}");
    while !free(&entry) {
        number += 1;
        entry = format!("{number}/{name}");
    }
    entry
}

/// Writes every stored source of the root scope to `archive` at its entry,
/// in source order. With threads to share the work, the bytes of a window of
/// entries, twice as many as the pool has threads, are produced on the pool
/// at once; otherwise each entry's bytes are produced as it is written. The
/// window bounds the bytes held. A package among them is rebuilt on the
/// calling thread. Every entry's bytes are produced in one resolver cache
/// scope, which shares the one open on the calling thread.
fn write_entries<W: Write + Seek>(
    graph: &pcp::LayerGraph,
    discovery: &Discovery<'_>,
    entries: &Entries,
    archive: &mut usdz::ArchiveWriter<W>,
    skipped: &mut Vec<String>,
) -> Result<()> {
    let stored: Vec<(&Source<'_>, &str)> = discovery
        .sources
        .iter()
        .zip(&entries.by_source)
        .filter(|(source, _)| source.stored())
        .map(|(source, entry)| (source, entry.as_str()))
        .chain(
            entries
                .again
                .iter()
                .map(|(index, entry)| (&discovery.sources[*index], entry.as_str())),
        )
        .collect();
    let registry = graph.layer_registry();
    let resolver = registry.resolver();
    let formats = registry.formats();
    let formats: &[&'static dyn sdf::FileFormat] = &formats;
    let scope = ar::CacheScope::begin();
    let cache = scope.handle();
    let window = match tf::par::is_parallel() {
        true => 2 * tf::par::threads(),
        false => 1,
    };
    for window in stored.chunks(window) {
        let jobs: Vec<_> = window.iter().map(|&(source, entry)| (Job::of(source), entry)).collect();
        let produced: Vec<_> = jobs
            .maybe_par_iter()
            .map(|(job, entry)| {
                let job = job.as_ref()?;
                let _scope = ar::CacheScope::begin_shared(&cache);
                Some(job.bytes(resolver, formats, entry, &entries.by_source, None))
            })
            .collect();
        for (&(source, entry), produced) in window.iter().zip(produced) {
            let bytes = match produced {
                Some(bytes) => bytes?,
                None => source_bytes(graph, source, entry, &entries.by_source, None, skipped)?,
            };
            archive.add_layer(entry, &bytes)?;
        }
    }
    Ok(())
}

/// What the bytes of a layer or file source are produced from, which a
/// thread of the pool can read.
enum Job<'s> {
    /// A layer, rewritten or copied.
    Layer(StoredLayer<'s>),
    /// Any other file, copied from where it resolved.
    Asset(&'s ar::ResolvedPath),
}

impl<'s> Job<'s> {
    /// The job of `source`, or `None` for a package, which is rebuilt on
    /// the calling thread, and a set of tiles, which is stored as no entry.
    fn of(source: &'s Source<'_>) -> Option<Self> {
        match &source.content {
            Content::Layer { layer, uses } => Some(Self::Layer(StoredLayer::new(layer, uses))),
            Content::Asset(resolved) => Some(Self::Asset(resolved)),
            Content::Package { .. } | Content::Tiles(_) => None,
        }
    }

    /// The bytes the source is stored as at `location`, its scope's sources
    /// at `entries` ([`source_bytes`]); `original` is its bytes as an entry
    /// of the enclosing package.
    fn bytes(
        &self,
        resolver: &dyn ar::Resolver,
        formats: &[&'static dyn sdf::FileFormat],
        location: &str,
        entries: &[String],
        original: Option<Vec<u8>>,
    ) -> Result<Vec<u8>> {
        match (self, original) {
            (Self::Layer(layer), original) => layer.bytes(resolver, formats, location, entries, original),
            (Self::Asset(_), Some(bytes)) => Ok(bytes),
            (Self::Asset(resolved), None) => read_asset(resolver, resolved),
        }
    }
}

/// A layer source as its bytes are produced: the layer's content, shared
/// with the layer, and what else they read of the layer.
struct StoredLayer<'s> {
    /// What the layer holds.
    content: Arc<sdf::Content>,
    /// Where the layer anchors the paths it authors.
    anchor: Option<ar::ResolvedPath>,
    /// Whether the layer holds unsaved edits.
    dirty: bool,
    /// The file the layer was read from.
    real_path: &'s str,
    /// The source each path the layer authors leads to.
    uses: &'s HashMap<String, Use>,
}

impl<'s> StoredLayer<'s> {
    /// The source `layer`, whose paths lead where `uses` says.
    fn new(layer: &'s sdf::Layer, uses: &'s HashMap<String, Use>) -> Self {
        Self {
            content: layer.shared_content(),
            anchor: layer.anchor_location(),
            dirty: layer.is_dirty(),
            real_path: layer.real_path(),
            uses,
        }
    }

    /// The layer stored at `location`, its scope's sources at `entries`,
    /// with its paths rewritten to reach their entries; `original` is its
    /// bytes as an entry of the enclosing package.
    fn bytes(
        &self,
        resolver: &dyn ar::Resolver,
        formats: &[&'static dyn sdf::FileFormat],
        location: &str,
        entries: &[String],
        original: Option<Vec<u8>>,
    ) -> Result<Vec<u8>> {
        let kinds = AssetKinds {
            resolver,
            formats,
            anchor: self.anchor.as_ref(),
        };
        let data = self.content.data();
        let edits = visit_asset_paths(kinds, data, self.content.identifier(), Visit::DISCOVER, |asset| {
            Ok(rewrite(location, asset.path, self.uses, entries))
        })?;
        if edits.is_empty()
            && !self.dirty
            && sdf::LayerRegistry::export_format(formats, location, ar::extension(location)).is_err()
        {
            // A layer its format cannot write, unedited and with no path to
            // rewrite, is stored as it was read, as C++ copies an unmodified
            // layer from its real path.
            return match original {
                Some(bytes) => Ok(bytes),
                None => read_asset(resolver, &ar::ResolvedPath::new(self.real_path)),
            };
        }
        if edits.is_empty() {
            serialize(formats, data, location)
        } else {
            let mut data = sdf::Data::from_abstract(data)?;
            apply_edits(&mut data, edits);
            serialize(formats, &data, location)
        }
    }
}

/// The bytes `source` is stored as at `location`, its scope's sources at
/// `entries`: a layer with its paths rewritten to reach their entries, a
/// package rebuilt around the layers the stage holds in it from `original`
/// (its bytes as an entry of the enclosing package) or from its location, any
/// other file as it is. What a rebuilt package leaves out is pushed onto
/// `skipped`.
fn source_bytes(
    graph: &pcp::LayerGraph,
    source: &Source<'_>,
    location: &str,
    entries: &[String],
    original: Option<Vec<u8>>,
    skipped: &mut Vec<String>,
) -> Result<Vec<u8>> {
    let registry = graph.layer_registry();
    let resolver = registry.resolver();
    let job = match &source.content {
        Content::Layer { layer, uses } => Job::Layer(StoredLayer::new(layer, uses)),
        Content::Asset(resolved) => Job::Asset(resolved),
        Content::Package { resolved, inside } => {
            let bytes = match original {
                Some(bytes) => bytes,
                None => read_asset(resolver, resolved)?,
            };
            return rebuild_package(graph, resolved, bytes, inside, skipped);
        }
        Content::Tiles(_) => unreachable!("a set of tiles is stored as no entry"),
    };
    job.bytes(resolver, &registry.formats(), location, entries, original)
}

/// `bytes`, the package at `resolved`, as they are while a rebuild from its
/// scope `inside` would write nothing they lack, as C++ copies a package
/// whole; otherwise rebuilt: each entry the stage holds a layer for
/// re-serialized from memory, each nested package holding one rebuilt the
/// same way, every other entry copied, and whatever those layers named
/// outside the package added at its entry.
///
/// Only a usdz is rebuilt, when [`carries`] says a rebuild writes something
/// new. A package of another format is stored as it was read while nothing
/// inside it needs carrying, and fails the packaging otherwise: an edited
/// layer inside it, or an asset outside it that a layer inside names.
fn rebuild_package(
    graph: &pcp::LayerGraph,
    resolved: &ar::ResolvedPath,
    bytes: Vec<u8>,
    inside: &Discovery<'_>,
    skipped: &mut Vec<String>,
) -> Result<Vec<u8>> {
    if inside.sources.is_empty() {
        return Ok(bytes);
    }
    let registry = graph.layer_registry();
    let resolver = registry.resolver();
    let location = resolved.as_str();
    if !is_usdz(resolver, location) {
        if !carries(resolver, inside, None) {
            return Ok(bytes);
        }
        let extension = resolver.extension(location);
        let format = sdf::layer_registry::by_extension(&registry.formats(), &extension)
            .map_or_else(|| tf::Token::from(&*extension), |format| format.format_id());
        return Err(sdf::ExportError::NotWritable { format }.into());
    }
    if !carries(resolver, inside, Some(location)) {
        return Ok(bytes);
    }
    let mut archive = zip::ZipArchive::new(Cursor::new(bytes.as_slice())).map_err(usdz::ArchiveError::from)?;
    let reserved: HashSet<String> = archive
        .file_names()
        .map(|name| name.map(Cow::into_owned))
        .collect::<Result<_, _>>()
        .map_err(usdz::ArchiveError::from)?;
    let entries = assign_entries(resolver, inside, "", reserved.clone());
    let external = external_entries(resolver, inside, &entries, Some(location), &reserved, skipped);
    let existing: HashMap<&str, usize> = inside
        .sources
        .iter()
        .enumerate()
        .filter_map(|(index, source)| match &source.placement {
            Placement::Entry(name) if source.stored() => Some((name.as_str(), index)),
            _ => None,
        })
        .collect();
    let mut rebuilt = usdz::ArchiveWriter::new(Cursor::new(Vec::new()));
    // TODO(rayon): each entry's bytes are produced independently of the
    // others, as `write_entries` produces the root scope's on the pool; only
    // the writes are in order.
    // Entries are copied in the order they are stored, so the entry stored
    // first, the package's root layer, stays first; the central directory
    // may list them in another order.
    let mut stored: Vec<(u64, usize)> = (0..archive.len())
        .map(|index| Ok((archive.by_index_data(index)?.header_start(), index)))
        .collect::<Result<_, zip::result::ZipError>>()
        .map_err(usdz::ArchiveError::from)?;
    stored.sort_unstable();
    for (_, index) in stored {
        let mut entry = archive.by_index(index).map_err(usdz::ArchiveError::from)?;
        let name = entry.name().map_err(usdz::ArchiveError::from)?.into_owned();
        let mut contents = Vec::new();
        entry.read_to_end(&mut contents)?;
        let contents = match existing.get(name.as_str()) {
            Some(&source) => source_bytes(
                graph,
                &inside.sources[source],
                &name,
                &entries.by_source,
                Some(contents),
                skipped,
            )?,
            None => contents,
        };
        rebuilt.add_layer(&name, &contents)?;
    }
    for (index, source) in inside.sources.iter().enumerate() {
        if matches!(source.placement, Placement::Named { .. } | Placement::Tile { .. }) && source.stored() {
            let contents = source_bytes(
                graph,
                source,
                &entries.by_source[index],
                &entries.by_source,
                None,
                skipped,
            )?;
            rebuilt.add_layer(&entries.by_source[index], &contents)?;
        }
    }
    for (index, entry) in &entries.again {
        let contents = source_bytes(graph, &inside.sources[*index], entry, &entries.by_source, None, skipped)?;
        rebuilt.add_layer(entry, &contents)?;
    }
    for (entry, bytes) in external {
        rebuilt.add_layer(&entry, &bytes)?;
    }
    Ok(rebuilt.finish()?.into_inner())
}

/// The path the layer at `location` reaches the entry of the source it
/// authored `path` for, when that is not `path` itself; `None` leaves the
/// path as authored, as it is for one that did not resolve. A path into a
/// package takes the part its use records. A path spelled with `\`, in
/// either part, is always rewritten, since a reader that keeps `\` as a
/// file-name byte (C++ on a POSIX host) would not reach the entry by it.
fn rewrite(location: &str, path: &str, uses: &HashMap<String, Use>, entries: &[String]) -> Option<String> {
    let Use { source, packaged } = uses.get(path)?;
    let entry = &entries[*source];
    let (to_source, authored) = split_use(path);
    if !respelled(&to_source, authored.as_deref(), packaged.as_deref())
        && kept_entry(location, &to_source).as_deref() == Some(entry)
    {
        return None;
    }
    let moved = path_to(location, entry);
    Some(match packaged {
        Some(inner) => ar::join_package_relative_path(&moved, inner),
        None => moved,
    })
}

/// Whether a path to `to_source`, naming the entry inside it as `authored`
/// where its use records `packaged`, is spelled as [`rewrite`] always
/// respells it: with a `\` before any package part, or naming the entry
/// inside the package by another spelling.
fn respelled(to_source: &str, authored: Option<&str>, packaged: Option<&str>) -> bool {
    to_source.contains('\\') || packaged.is_some_and(|packaged| Some(packaged) != authored)
}

/// Whether `dependency` lies inside the package at `package`, at any depth,
/// where a scope's [`external_entries`] leaves it in place.
fn within(dependency: &ar::ResolvedPath, package: Option<&str>) -> bool {
    package.is_some_and(|package| {
        ar::enclosing_packages(dependency.as_str())
            .iter()
            .any(|outer| outer == package)
    })
}

/// Whether a package with the scope `inside` needs something carried into
/// it that its stored bytes lack: an edited layer, an asset outside it that
/// a layer inside names, a path a layer inside names something by that
/// stops reaching it once the package moves ([`moves_away`]), or any of
/// these within a package nested in it.
///
/// With `rebuilt`, the location of the usdz a rebuild would write, it also
/// answers whether that rebuild writes anything else the stored bytes lack:
/// a layer inside read from an older version of the package than the one
/// stored now, a path a layer inside spells as [`rewrite`] always respells
/// it, or a dependency of a layer inside that lies outside the package,
/// which the rebuild reports as skipped ([`external_entries`]). A path the rebuild
/// rewrites only to reach the same entry by another route is no reason to
/// rebuild, as C++ copies a package whole.
fn carries(resolver: &dyn ar::Resolver, inside: &Discovery<'_>, rebuilt: Option<&str>) -> bool {
    inside.sources.iter().any(|source| {
        let Placement::Entry(entry) = &source.placement else {
            return true;
        };
        match &source.content {
            Content::Layer { layer, uses } => {
                layer.is_dirty()
                    || rebuilt.is_some() && !layer.is_current(resolver)
                    || uses.iter().any(|(path, used)| {
                        moves_away(resolver, inside, entry, path)
                            || rebuilt.is_some() && {
                                let (to_source, authored) = split_use(path);
                                respelled(&to_source, authored.as_deref(), used.packaged.as_deref())
                            }
                    })
                    || rebuilt.is_some_and(|location| {
                        layer
                            .external_dependencies()
                            .any(|dependency| !within(dependency, Some(location)))
                    })
            }
            Content::Package { resolved, inside } => {
                let nested = resolved.as_str();
                carries(
                    resolver,
                    inside,
                    rebuilt.and(is_usdz(resolver, nested).then_some(nested)),
                )
            }
            Content::Asset(_) | Content::Tiles(_) => false,
        }
    })
}

/// Whether the package at `location` is a usdz, the one package format
/// packaging rebuilds.
fn is_usdz(resolver: &dyn ar::Resolver, location: &str) -> bool {
    resolver
        .package(location)
        .is_some_and(|reader| (reader as &dyn Any).is::<usdz::UsdzResolver>())
}

/// `path` split into the path to its outermost package, or the whole path
/// outside one, and the path inside that package.
fn split_use(path: &str) -> (String, Option<String>) {
    match ar::split_package_relative_path_outer(path) {
        Some((package, inner)) => (package, Some(inner)),
        None => (path.to_owned(), None),
    }
}

/// Whether `path`, authored in the layer stored at `entry` of a package with
/// the scope `inside`, stops reaching what it names once the package moves:
/// an absolute path or a URI, or a package-relative one whose package the
/// anchoring rules find beside the package file rather than inside it, as
/// `x.bundle[tex.png]` names `x.bundle` from inside `x.bundle`. A package
/// spelled from `.` (`./inner.usdz[tex.png]`), or named by an entry the
/// package holds, stays inside it.
// TODO: this re-derives an anchoring decision: the package's root layer's
// directory, where anchoring also looks, is not consulted, so a path found
// there refuses the package. The generalization is for `sdf::absolute_path_with`
// to report which rule placed a path, in the package or beside it, and for
// export to read that.
fn moves_away(resolver: &dyn ar::Resolver, inside: &Discovery<'_>, entry: &str, path: &str) -> bool {
    if !ar::is_relative_path(path) || resolver.is_uri(path) {
        return true;
    }
    let Some((package, _)) = ar::split_authored_package(path) else {
        return false;
    };
    if ar::is_file_relative_path(&package) {
        return false;
    }
    let directory = entry.rsplit_once('/').map_or("", |(directory, _)| directory);
    let held = |name: &str| {
        inside
            .sources
            .iter()
            .any(|source| matches!(&source.placement, Placement::Entry(stored) if stored == name))
    };
    !held(&ar::join_packaged_path(directory, &package)) && !held(&ar::join_packaged_path("", &package))
}

/// The entry a path authored relative to the layer at `location` (`./a.usda`,
/// `../tex/t.png`) reaches, or `None` for any other path or one leading out
/// of the package.
fn kept_entry(location: &str, path: &str) -> Option<String> {
    if !ar::is_file_relative_path(path) {
        return None;
    }
    let directory = location.rsplit_once('/').map_or("", |(directory, _)| directory);
    ar::join_within_package(directory, path)
}

/// The path from the layer at `location` to `entry`.
fn path_to(location: &str, entry: &str) -> String {
    format!("{}{entry}", "../".repeat(location.matches('/').count()))
}

/// The bytes of the asset at `resolved`.
fn read_asset(resolver: &dyn ar::Resolver, resolved: &ar::ResolvedPath) -> Result<Vec<u8>> {
    Ok(resolver.open_asset(resolved)?.read_all()?)
}

/// Serializes `data` in the format among `formats` that the extension of
/// `location` names.
fn serialize(formats: &[&'static dyn sdf::FileFormat], data: &dyn AbstractData, location: &str) -> Result<Vec<u8>> {
    let mut bytes = Cursor::new(Vec::new());
    let format = sdf::LayerRegistry::export_format(formats, location, ar::extension(location))?;
    format.write(data, &mut bytes, &sdf::FileFormatArgs::new())?;
    Ok(bytes.into_inner())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vt;
    use std::fs;
    use std::time::Duration;

    use crate::ar::Resolver;
    use crate::sdf::layer_registry::tests::{BUNDLE, PLANTED, bundle};
    use crate::sdf::usdz::ArchiveWriter;
    use crate::usd::stage::tests::attribute_value;
    use crate::usd_utils::all_dependencies;
    use crate::usd_utils::discover::tests::{open, write};

    /// The archive's entry names in order, and the text of its `.usda` entries.
    fn entries(path: &Path) -> (Vec<String>, HashMap<String, String>) {
        let mut archive = zip::ZipArchive::new(fs::File::open(path).unwrap()).unwrap();
        let mut names = Vec::new();
        let mut texts = HashMap::new();
        for index in 0..archive.len() {
            let mut entry = archive.by_index(index).unwrap();
            let name = entry.name().unwrap().into_owned();
            if name.ends_with(".usda") {
                let mut text = String::new();
                entry.read_to_string(&mut text).unwrap();
                texts.insert(name.clone(), text);
            }
            names.push(name);
        }
        (names, texts)
    }

    /// The entry names of the package at `packaged`, a path into one or more
    /// packages, and the text of its `.usda` entries.
    fn nested_entries(packaged: &str) -> (Vec<String>, HashMap<String, String>) {
        let bytes = crate::sdf::layer_registry::tests::dispatcher()
            .open_asset(&ar::ResolvedPath::new(packaged))
            .unwrap()
            .read_all()
            .unwrap();
        let mut archive = zip::ZipArchive::new(Cursor::new(bytes)).unwrap();
        let mut names = Vec::new();
        let mut texts = HashMap::new();
        for index in 0..archive.len() {
            let mut entry = archive.by_index(index).unwrap();
            let name = entry.name().unwrap().into_owned();
            if name.ends_with(".usda") {
                let mut text = String::new();
                entry.read_to_string(&mut text).unwrap();
                texts.insert(name.clone(), text);
            }
            names.push(name);
        }
        (names, texts)
    }

    /// Leaves an unsaved comment on each layer `stage` holds for `root` whose
    /// identifier ends with `name`, so packaging carries it.
    fn comment(stage: &Stage, root: &str, name: &str) -> Result<()> {
        for identifier in all_dependencies(stage, root)?
            .layers
            .iter()
            .filter(|layer| layer.ends_with(name))
        {
            stage.layer(identifier)?.unwrap().edit(|edit| {
                edit.data_mut().set_field(
                    &sdf::Path::abs_root(),
                    sdf::FieldKey::Comment.as_str(),
                    vt::Value::String("edited".into()),
                );
                Ok(())
            })?;
        }
        Ok(())
    }

    const ROOT: &str = r#"#usda 1.0
(
    subLayers = [@./layers/s.usda@]
)

def "A" (
    prepend references = @./sub/a.usda@</A>
)
{
}

def "B" (
    prepend references = @../outside/b.usda@</B>
)
{
}

def "C" (
    prepend references = @c.usda@</C>
)
{
}

def "M" (
    prepend references = @./missing.usda@
)
{
}

def "N" (
    prepend references = @../pk/inner.usdz[second.usda]@</Second>
)
{
}

def "T"
{
    asset tex = @./tex/t.png@
}
"#;

    /// A file of a format the stage reads but cannot write, with no path to
    /// rewrite, is packaged as it was read.
    #[test]
    fn read_only_layer_copied() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" {\n    asset look = @look.planted@\n}\n",
        );
        write(dir.path(), "look.planted", "Scene\n");
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let stage = Stage::builder().format(&PLANTED).open(&root)?;
        let output = dir.path().join("out.usdz");
        let skipped = create_usdz_package(&stage, &root, &output, None)?;
        assert!(skipped.is_empty(), "{skipped:?}");
        let (names, _) = entries(&output);
        let look = names
            .iter()
            .find(|name| name.ends_with("look.planted"))
            .expect("the look is packaged");
        let packaged = usdz::Archive::open(&output)?.entry(look)?;
        assert_eq!(&*packaged, b"Scene\n");
        Ok(())
    }

    /// A package of a format other than usdz is stored as it was read while
    /// nothing inside it needs carrying, and fails the package once a layer
    /// inside it is edited.
    #[test]
    fn package_format_stored() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let bytes = bundle(&[("root.usda", b"#usda 1.0\ndef \"A\" {}\n")]);
        fs::write(dir.path().join("x.bundle"), &bytes)?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"S\" (\n    references = @x.bundle@</A>\n)\n{\n}\n",
        );
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let registry = sdf::LayerRegistry::default();
        let stage = Stage::builder()
            .registry(registry.clone())
            .format(&BUNDLE)
            .open(&root)?;
        // Composing the reference loads the bundle's root layer into the stage.
        assert!(stage.prim("/S")?.is_valid()?);
        let stored = dir.path().join("stored.usdz");
        create_usdz_package(&stage, &root, &stored, None)?;
        let (names, _) = entries(&stored);
        let entry = names
            .iter()
            .find(|name| name.ends_with("x.bundle"))
            .expect("the bundle is packaged");
        assert_eq!(&*usdz::Archive::open(&stored)?.entry(entry)?, bytes.as_slice());

        let layer = registry
            .find(dir.path().join("x.bundle").to_string_lossy(), None)?
            .expect("the stage holds the bundle's root layer");
        layer.edit(|edit| {
            sdf::PrimSpec::new(edit.data_mut(), "/Edited", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        assert!(create_usdz_package(&stage, &root, dir.path().join("edited.usdz"), None).is_err());
        Ok(())
    }

    /// A layer inside a package of another format that names an entry of it
    /// by an absolute path fails the package: the path stops reaching the
    /// entry once the package moves, and the package cannot be rewritten.
    #[test]
    fn package_format_absolute_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("x.bundle");
        let entry = format!("{}[tex.png]", path.display()).replace('\\', "/");
        let layer = format!("#usda 1.0\ndef \"A\" {{\n    asset tex = @{entry}@\n}}\n");
        fs::write(&path, bundle(&[("root.usda", layer.as_bytes()), ("tex.png", b"png")]))?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"S\" (\n    references = @x.bundle@</A>\n)\n{\n}\n",
        );
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let stage = Stage::builder().format(&BUNDLE).open(&root)?;
        assert!(stage.prim("/S")?.is_valid()?);
        assert!(create_usdz_package(&stage, &root, dir.path().join("out.usdz"), None).is_err());
        Ok(())
    }

    /// A layer inside a package of another format that names an entry of it
    /// through the package's own name (`x.bundle[tex.png]`) fails the package:
    /// that path reaches the entry only beside the package's original file.
    #[test]
    fn package_format_named_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let layer = b"#usda 1.0\ndef \"A\" {\n    asset tex = @x.bundle[tex.png]@\n}\n";
        fs::write(
            dir.path().join("x.bundle"),
            bundle(&[("root.usda", layer), ("tex.png", b"png")]),
        )?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"S\" (\n    references = @x.bundle@</A>\n)\n{\n}\n",
        );
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let stage = Stage::builder().format(&BUNDLE).open(&root)?;
        assert!(stage.prim("/S")?.is_valid()?);
        assert!(create_usdz_package(&stage, &root, dir.path().join("out.usdz"), None).is_err());
        Ok(())
    }

    /// A clean package of another format whose layers name a package nested
    /// in it from `.` is stored whole: the path reaches its entry wherever
    /// the package moves.
    #[test]
    fn package_format_nested_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let inner = usdz::tests::package(&[("tex.png", b"png")]);
        let layer = b"#usda 1.0\ndef \"A\" {\n    asset tex = @./inner.usdz[tex.png]@\n}\n";
        let bytes = bundle(&[("root.usda", layer), ("inner.usdz", &inner)]);
        fs::write(dir.path().join("x.bundle"), &bytes)?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"S\" (\n    references = @x.bundle@</A>\n)\n{\n}\n",
        );
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let stage = Stage::builder().format(&BUNDLE).open(&root)?;
        assert!(stage.prim("/S")?.is_valid()?);
        let output = dir.path().join("out.usdz");
        let skipped = create_usdz_package(&stage, &root, &output, None)?;
        assert!(skipped.is_empty(), "{skipped:?}");
        let (names, _) = entries(&output);
        let entry = names
            .iter()
            .find(|name| name.ends_with("x.bundle"))
            .expect("the bundle is packaged");
        assert_eq!(&*usdz::Archive::open(&output)?.entry(entry)?, bytes.as_slice());
        Ok(())
    }

    /// An edit in a usdz nested in a package of another format fails the
    /// package too: the outer package cannot carry it.
    #[test]
    fn nested_package_edit() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let inner = usdz::tests::package(&[("root.usda", b"#usda 1.0\ndef \"I\" {}\n")]);
        let outer = bundle(&[
            (
                "root.usda",
                b"#usda 1.0\ndef \"A\" (\n    references = @./inner.usdz@</I>\n)\n{\n}\n",
            ),
            ("inner.usdz", &inner),
        ]);
        fs::write(dir.path().join("x.bundle"), outer)?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"S\" (\n    references = @x.bundle@</A>\n)\n{\n}\n",
        );
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let stage = Stage::builder().format(&BUNDLE).open(&root)?;
        assert!(stage.prim("/S")?.is_valid()?);
        let dependencies = all_dependencies(&stage, &root)?;
        let nested = dependencies
            .layers
            .iter()
            .find(|layer| layer.contains("inner.usdz"))
            .expect("the nested package's layer is held");
        stage.layer(nested)?.expect("the stage holds it").edit(|edit| {
            sdf::PrimSpec::new(edit.data_mut(), "/Edited", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        assert!(create_usdz_package(&stage, &root, dir.path().join("out.usdz"), None).is_err());
        Ok(())
    }

    /// A layer of a format that cannot write, edited in memory, fails the
    /// package rather than having the edit dropped.
    #[test]
    fn read_only_edit_refused() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\n(\n    subLayers = [@look.planted@]\n)\n",
        );
        write(dir.path(), "look.planted", "Look\n");
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let registry = sdf::LayerRegistry::default();
        let stage = Stage::builder()
            .registry(registry.clone())
            .format(&PLANTED)
            .open(&root)?;
        let look = registry
            .find(dir.path().join("look.planted").to_string_lossy(), None)?
            .expect("the stage holds the look");
        look.edit(|edit| {
            sdf::PrimSpec::new(edit.data_mut(), "/Edited", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        let output = dir.path().join("out.usdz");
        assert!(create_usdz_package(&stage, &root, &output, None).is_err());
        Ok(())
    }

    /// A moved entry ends in the extension its resolver reads.
    #[test]
    fn entry_keeps_extension() {
        assert_eq!(with_extension("scene.usdz?rev=2".into(), "usdz"), "scene.usdz");
        assert_eq!(with_extension("scene.USDZ".into(), "usdz"), "scene.USDZ");
        assert_eq!(with_extension("scene".into(), "usdz"), "scene.usdz");
        assert_eq!(with_extension("notes".into(), ""), "notes");
    }

    /// The layout C++ gives the same scene, with two differences: the paths a
    /// layer in a subdirectory authors are made to reach their moved entries
    /// (C++ 25.05 writes `0/d.usda` in `sub/a.usda`, which resolves to
    /// `sub/0/d.usda`), and the texture `0/b.usda` reaches by its own
    /// relative path is the one entry it already has (C++ copies it again at
    /// `scene/tex/t.png`).
    #[test]
    fn layout_matches_cpp() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let base = dir.path();
        write(base, "scene/root.usda", ROOT);
        write(
            base,
            "scene/layers/s.usda",
            "#usda 1.0\ndef \"S\" {\n    int probe = 1\n}\n",
        );
        write(
            base,
            "scene/sub/a.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @../../outside/d.usda@</D>\n)\n{\n    asset up = @../tex/t.png@\n}\n",
        );
        write(
            base,
            "outside/b.usda",
            "#usda 1.0\ndef \"B\" {\n    asset t = @../scene/tex/t.png@\n    int probe = 3\n}\n",
        );
        write(base, "outside/d.usda", "#usda 1.0\ndef \"D\" {\n    int probe = 4\n}\n");
        write(base, "scene/c.usda", "#usda 1.0\ndef \"C\" {\n    int probe = 5\n}\n");
        write(base, "scene/tex/t.png", "PNG");
        fs::create_dir_all(base.join("pk"))?;
        let mut inner = ArchiveWriter::create(base.join("pk/inner.usdz"))?;
        inner.add_layer("inner.usda", b"#usda 1.0\ndef \"Inner\" {\n}\n")?;
        inner.add_layer("second.usda", b"#usda 1.0\ndef \"Second\" {\n    int probe = 6\n}\n")?;
        inner.finish()?;

        let (root, stage) = open(base, "scene/root.usda")?;
        let output = base.join("out.usdz");
        let skipped = create_usdz_package(&stage, &root, &output, None)?;
        assert_eq!(skipped.len(), 1);
        assert!(Path::new(&skipped[0]).ends_with("scene/missing.usda"));
        assert_eq!(
            fs::read_dir(base)?.count(),
            4,
            "no staging file left beside the package"
        );

        let (names, texts) = entries(&output);
        assert_eq!(
            names,
            [
                "root.usda",
                "layers/s.usda",
                "sub/a.usda",
                "0/b.usda",
                "1/c.usda",
                "2/inner.usdz",
                "tex/t.png",
                "0/d.usda",
            ]
        );
        let root_text = &texts["root.usda"];
        for path in [
            "@./layers/s.usda@",
            "@./sub/a.usda@",
            "@0/b.usda@",
            "@1/c.usda@",
            "@./missing.usda@",
            "@2/inner.usdz[second.usda]@",
            "@./tex/t.png@",
        ] {
            assert!(root_text.contains(path), "{path} in {root_text}");
        }
        assert!(texts["sub/a.usda"].contains("@../0/d.usda@"));
        assert!(texts["sub/a.usda"].contains("@../tex/t.png@"));
        assert!(texts["0/b.usda"].contains("@../tex/t.png@"));

        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/S.probe"), Some(vt::Value::Int(1)));
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(4)));
        assert_eq!(attribute_value(&packaged, "/B.probe"), Some(vt::Value::Int(3)));
        assert_eq!(attribute_value(&packaged, "/C.probe"), Some(vt::Value::Int(5)));
        assert_eq!(attribute_value(&packaged, "/N.probe"), Some(vt::Value::Int(6)));
        Ok(())
    }

    /// The root keeps its unsaved edits and takes the given first entry name.
    #[test]
    fn unsaved_edits_first_layer_name() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "root.usda", "#usda 1.0\ndef \"A\" {\n}\n");
        let (root, stage) = open(dir.path(), "root.usda")?;
        stage.define_prim("/Edited")?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, Some("scene.usdc"))?;

        assert_eq!(entries(&output).0, ["scene.usdc"]);
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert!(packaged.prim("/Edited")?.is_valid()?);
        Ok(())
    }

    /// A layer the stage does not hold is packaged from memory with what it
    /// names through the stage, under the name it is given. An anonymous one
    /// has no file name to default to.
    #[test]
    fn unheld_layer_packaged() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "root.usda", "#usda 1.0\ndef \"A\" {\n}\n");
        write(
            dir.path(),
            "part.usda",
            "#usda 1.0\ndef \"Part\" {\n    int probe = 7\n}\n",
        );
        let (_, stage) = open(dir.path(), "root.usda")?;
        let part = dir.path().join("part.usda");
        let layer = sdf::Layer::from_bytes(
            "flattened",
            format!(
                "#usda 1.0\ndef \"Flat\" (\n    prepend references = @{}@</Part>\n)\n{{\n}}\n",
                part.display()
            )
            .into_bytes(),
        )?;
        let output = dir.path().join("out.usdz");
        let error = create_usdz_package(&stage, &layer, &output, None).unwrap_err();
        assert!(
            matches!(&error, Error::Archive(archive) if matches!(**archive, usdz::ArchiveError::InvalidEntryName { .. })),
            "{error}"
        );
        assert!(!output.exists());

        let skipped = create_usdz_package(&stage, &layer, &output, Some("flat.usdc"))?;
        assert!(skipped.is_empty());
        assert_eq!(entries(&output).0, ["flat.usdc", "0/part.usda"]);
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/Flat.probe"), Some(7.into()));

        let dependencies = all_dependencies(&stage, &layer)?;
        assert_eq!(dependencies.layers.len(), 2);
        assert_eq!(dependencies.layers[0], layer.identifier());
        assert!(dependencies.layers[1].ends_with("part.usda"));
        Ok(())
    }

    /// A layer found through a search path is stored once, from memory, when
    /// a path anchored to the file it was read from leads back to it.
    #[test]
    fn search_path_self_reference() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "stage.usda", "#usda 1.0\n");
        write(
            dir.path(),
            "model.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./model.usda@</B>\n)\n{\n}\n\ndef \"B\" {\n    int probe = 1\n}\n",
        );
        let (_, stage) = open(dir.path(), "stage.usda")?;
        let mut layer = sdf::Layer::open_with(ar::DefaultResolver::with_search_paths([dir.path()]), "model.usda")?;
        assert_eq!(layer.identifier(), "model.usda");
        layer.edit(|edit| {
            edit.data_mut()
                .set_field(&sdf::Path::new("/B.probe")?, sdf::FieldKey::Default.as_str(), 5.into());
            Ok(())
        })?;

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &layer, &output, None)?;
        assert_eq!(entries(&output).0, ["model.usda"]);
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(5.into()));
        Ok(())
    }

    /// A layer reached first by its path and later through a search path is
    /// one source.
    #[test]
    fn search_path_after_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\n(\n    subLayers = [@./lib/model.usda@, @./a.usda@]\n)\n",
        );
        write(
            dir.path(),
            "a.usda",
            "#usda 1.0\n(\n    subLayers = [@model.usda@]\n)\n",
        );
        write(dir.path(), "lib/model.usda", "#usda 1.0\n");
        let root = dir.path().join("root.usda").to_str().unwrap().to_owned();
        let stage = Stage::builder()
            .resolver(ar::DefaultResolver::with_search_paths([dir.path().join("lib")]))
            .open(&root)?;

        assert_eq!(all_dependencies(&stage, &root)?.layers.len(), 3);
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        assert_eq!(entries(&output).0, ["root.usda", "lib/model.usda", "a.usda"]);
        Ok(())
    }

    /// A package and its default layer are two sources, as in C++.
    #[test]
    fn package_default_layer_apart() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = ArchiveWriter::create(dir.path().join("x.usdz"))?;
        writer.add_layer("default.usda", b"#usda 1.0\n")?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\n(\n    subLayers = [@./x.usdz@, @./x.usdz[default.usda]@]\n)\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(all_dependencies(&stage, &root)?.layers.len(), 3);
        Ok(())
    }

    /// A source reached by different paths from different entries is stored
    /// once. A reference deleted in one layer and prepended in another still
    /// names the same target after packaging.
    #[test]
    fn one_entry_per_source() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(
            dir.path(),
            "scene/root.usda",
            "#usda 1.0\n(\n    subLayers = [@weak.usda@]\n)\ndef \"A\" (\n    delete references = @./ref.usda@</R>\n)\n{\n}\n",
        );
        write(
            dir.path(),
            "scene/weak.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./ref.usda@</R>\n)\n{\n}\n",
        );
        write(
            dir.path(),
            "scene/ref.usda",
            "#usda 1.0\ndef \"R\" {\n    int probe = 42\n}\n",
        );
        let (root, stage) = open(dir.path(), "scene/root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), None);

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let (names, texts) = entries(&output);
        assert_eq!(names, ["root.usda", "0/weak.usda", "ref.usda"]);
        assert!(
            texts["0/weak.usda"].contains("@../ref.usda@"),
            "{}",
            texts["0/weak.usda"]
        );
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), None);
        Ok(())
    }

    /// A first layer name the package could not open at is refused before
    /// anything is written.
    #[test]
    fn first_layer_name_not_layer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "root.usda", "#usda 1.0\ndef \"A\" {\n}\n");
        let (root, stage) = open(dir.path(), "root.usda")?;
        let output = dir.path().join("out.usdz");
        let error = create_usdz_package(&stage, &root, &output, Some("root.usdz")).unwrap_err();
        assert!(
            matches!(&error, Error::Archive(archive) if matches!(**archive, usdz::ArchiveError::InvalidEntryName { .. })),
            "{error}"
        );
        assert!(!output.exists());
        Ok(())
    }

    /// A missing texture fails the package, as in C++, before anything is
    /// written.
    #[test]
    fn missing_asset_fails() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" {\n    asset t = @./missing.png@\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        let output = dir.path().join("out.usdz");
        let error = create_usdz_package(&stage, &root, &output, None).unwrap_err();
        assert!(
            matches!(&error, Error::UnresolvedAsset(path) if path.ends_with("missing.png")),
            "{error}"
        );
        assert!(!output.exists());
        Ok(())
    }

    /// A stage opened from a package repackages its entries in place.
    #[test]
    fn repackages_a_package() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("source.usdz");
        let mut writer = ArchiveWriter::create(&source)?;
        writer.add_layer(
            "root.usda",
            b"#usda 1.0\ndef \"A\" (\n    prepend references = @./sub/inner.usda@</I>\n)\n{\n}\n",
        )?;
        writer.add_layer(
            "sub/inner.usda",
            b"#usda 1.0\ndef \"I\" {\n    asset t = @../tex.png@\n    int probe = 7\n}\n",
        )?;
        writer.add_layer("tex.png", b"PNG")?;
        writer.finish()?;

        let stage = Stage::open(source.to_str().unwrap())?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, source.to_str().unwrap(), &output, None)?;
        assert_eq!(entries(&output).0, ["root.usda", "sub/inner.usda", "tex.png"]);
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(7)));
        Ok(())
    }

    /// A search path inside a package moves to a numbered directory under its
    /// file name, with no bracket from the package path. A set of tiles moves
    /// the same way, at the package root or in a directory.
    #[test]
    fn repackages_search_paths() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("source.usdz");
        let mut writer = ArchiveWriter::create(&source)?;
        writer.add_layer(
            "root.usda",
            b"#usda 1.0\n(\n    subLayers = [@sub/inner.usda@, @top.usda@]\n)\ndef \"R\" {\n    asset r = @r.<UDIM>.png@\n}\n",
        )?;
        writer.add_layer(
            "sub/inner.usda",
            b"#usda 1.0\ndef \"I\" {\n    asset t = @tex/a.png@\n    asset u = @tex/b.<UDIM>.png@\n    int probe = 7\n}\n",
        )?;
        writer.add_layer("sub/tex/a.png", b"PNG")?;
        writer.add_layer("sub/tex/b.1001.png", b"PNG")?;
        writer.add_layer("r.1001.png", b"PNG")?;
        writer.add_layer("top.usda", b"#usda 1.0\ndef \"T\" {\n    int probe = 8\n}\n")?;
        writer.finish()?;

        let stage = Stage::open(source.to_str().unwrap())?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, source.to_str().unwrap(), &output, None)?;
        let (names, texts) = entries(&output);
        assert_eq!(
            names,
            [
                "root.usda",
                "0/inner.usda",
                "1/top.usda",
                "1/r.1001.png",
                "2/a.png",
                "2/b.1001.png"
            ]
        );
        assert!(texts["root.usda"].contains("@1/r.<UDIM>.png@"));
        assert!(texts["0/inner.usda"].contains("2/b.<UDIM>.png@"));
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/I.probe"), Some(vt::Value::Int(7)));
        assert_eq!(attribute_value(&packaged, "/T.probe"), Some(vt::Value::Int(8)));
        let asset = attribute_value(&packaged, "/I.t")
            .and_then(|value| value.try_as_asset_path())
            .expect("the packaged texture is an asset");
        let resolved = asset.resolved_path().expect("the packaged texture resolves");
        assert!(resolved.ends_with("out.usdz[2/a.png]"), "{resolved}");
        Ok(())
    }

    /// A package written over the package the stage was opened from reads
    /// its sources from the original, which stays until the package is
    /// complete.
    #[test]
    fn repackages_onto_itself() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("scene.usdz");
        let mut writer = ArchiveWriter::create(&source)?;
        writer.add_layer(
            "root.usda",
            b"#usda 1.0\ndef \"A\" {\n    asset t = @./tex.png@\n    int probe = 7\n}\n",
        )?;
        writer.add_layer("tex.png", b"PNG")?;
        writer.finish()?;

        let stage = Stage::open(source.to_str().unwrap())?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(7)));
        create_usdz_package(&stage, source.to_str().unwrap(), &source, None)?;
        assert_eq!(fs::read_dir(dir.path())?.count(), 1, "only the package is left");
        assert_eq!(entries(&source).0, ["root.usda", "tex.png"]);
        let packaged = Stage::open(source.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(7)));
        Ok(())
    }

    /// A live layer naming its package's default layer, live too, finds that
    /// layer, so the package written carries the default layer's edits.
    #[test]
    fn sibling_names_default_layer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer("first.usda", b"#usda 1.0\ndef \"R\" {\n    int probe = 1\n}\n")?;
        writer.add_layer(
            "other.usda",
            b"#usda 1.0\ndef \"S\" (\n    prepend references = @./first.usda@</R>\n)\n{\n}\n",
        )?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\ndef \"B\" (\n    prepend references = @./pkg.usdz[other.usda]@</S>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(1)));
        assert_eq!(attribute_value(&stage, "/B.probe"), Some(vt::Value::Int(1)));
        let dependencies = all_dependencies(&stage, &root)?;
        let default_layer = dependencies
            .layers
            .iter()
            .find(|layer| layer.ends_with("pkg.usdz"))
            .expect("the package's default layer");
        let probe = sdf::path("/R.probe")?;
        stage.layer(default_layer)?.unwrap().edit(|edit| {
            edit.data_mut()
                .set_field(&probe, sdf::FieldKey::Default.as_str(), vt::Value::Int(42));
            Ok(())
        })?;

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(42)));
        assert_eq!(attribute_value(&packaged, "/B.probe"), Some(vt::Value::Int(42)));
        Ok(())
    }

    /// A path from a live layer into a package nested beside it, found
    /// already through another path, that names an entry which does not
    /// exist is reported as skipped.
    #[test]
    fn missing_nested_entry() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut inner = ArchiveWriter::new(Cursor::new(Vec::new()));
        inner.add_layer("a.usda", b"#usda 1.0\ndef \"R\" {\n    int probe = 1\n}\n")?;
        let inner = inner.finish()?.into_inner();
        let mut outer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        outer.add_layer(
            "first.usda",
            b"#usda 1.0\ndef \"R\" (\n    prepend references = [@./inner.usdz[a.usda]@</R>, @./inner.usdz[missing.usda]@</R>]\n)\n{\n}\n",
        )?;
        outer.add_layer("inner.usdz", &inner)?;
        outer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(1)));
        let skipped = create_usdz_package(&stage, &root, dir.path().join("out.usdz"), None)?;
        assert_eq!(skipped.len(), 1, "{skipped:?}");
        assert!(
            skipped[0].ends_with("pkg.usdz[inner.usdz[missing.usda]]"),
            "{skipped:?}"
        );
        Ok(())
    }

    /// A path from a live layer two packages deep beside it keeps its
    /// brackets through the package written.
    #[test]
    fn deeper_entry_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut n2 = ArchiveWriter::new(Cursor::new(Vec::new()));
        n2.add_layer("a.png", b"PNG")?;
        let n2 = n2.finish()?.into_inner();
        let mut n1 = ArchiveWriter::new(Cursor::new(Vec::new()));
        n1.add_layer("n2.usdz", &n2)?;
        let n1 = n1.finish()?.into_inner();
        let mut outer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        outer.add_layer(
            "first.usda",
            b"#usda 1.0\ndef \"R\" {\n    asset t = @./n1.usdz[n2.usdz[a.png]]@\n}\n",
        )?;
        outer.add_layer("n1.usdz", &n1)?;
        outer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert!(stage.prim("/A")?.is_valid()?);
        comment(&stage, &root, "pkg.usdz")?;
        let output = dir.path().join("out.usdz");
        let skipped = create_usdz_package(&stage, &root, &output, None)?;
        assert!(skipped.is_empty(), "{skipped:?}");
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
        let (names, texts) = nested_entries(&nested);
        assert_eq!(names, ["first.usda", "n1.usdz"]);
        assert!(texts["first.usda"].contains("edited"), "{}", texts["first.usda"]);
        assert!(
            texts["first.usda"].contains("@./n1.usdz[n2.usdz[a.png]]@"),
            "{}",
            texts["first.usda"]
        );
        Ok(())
    }

    /// A package a live layer names beside itself inside its own package,
    /// and which does not exist, is reported as skipped.
    #[test]
    fn missing_sibling_package() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer(
            "first.usda",
            b"#usda 1.0\ndef \"R\" (\n    prepend references = @./missing.usdz@</R>\n)\n{\n}\n",
        )?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        // Composing the reference loads the packaged layer into the stage.
        assert!(stage.prim("/A")?.is_valid()?);
        let skipped = create_usdz_package(&stage, &root, dir.path().join("out.usdz"), None)?;
        assert_eq!(skipped.len(), 1, "{skipped:?}");
        assert!(skipped[0].ends_with("pkg.usdz[missing.usdz]"), "{skipped:?}");
        Ok(())
    }

    /// The layers the stage holds inside a referenced package, its default
    /// one and one named by entry, are re-serialized from memory with their
    /// unsaved edits, while the other entries are copied.
    #[test]
    fn nested_package_edits_kept() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer("first.usda", b"#usda 1.0\ndef \"R\" {\n    int probe = 1\n}\n")?;
        writer.add_layer("other.usda", b"#usda 1.0\ndef \"R\" {\n    int probe = 1\n}\n")?;
        writer.add_layer("tex.png", b"PNG")?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\ndef \"B\" (\n    prepend references = @./pkg.usdz[other.usda]@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        // Composing the references loads the packaged layers into the stage.
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(1)));
        assert_eq!(attribute_value(&stage, "/B.probe"), Some(vt::Value::Int(1)));
        let dependencies = all_dependencies(&stage, &root)?;
        let probe = sdf::path("/R.probe")?;
        for identifier in dependencies.layers.iter().filter(|layer| layer.contains("pkg.usdz")) {
            stage.layer(identifier)?.unwrap().edit(|edit| {
                edit.data_mut()
                    .set_field(&probe, sdf::FieldKey::Default.as_str(), vt::Value::Int(42));
                Ok(())
            })?;
        }

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        assert_eq!(entries(&output).0, ["root.usda", "pkg.usdz"]);
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
        assert_eq!(nested_entries(&nested).0, ["first.usda", "other.usda", "tex.png"]);

        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(42)));
        assert_eq!(attribute_value(&packaged, "/B.probe"), Some(vt::Value::Int(42)));
        Ok(())
    }

    /// An edited layer at an entry whose name holds brackets is re-serialized
    /// at that entry.
    #[test]
    fn bracket_entry_edit_kept() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer("first.usda", b"#usda 1.0\n")?;
        writer.add_layer("mesh[1].usda", b"#usda 1.0\ndef \"R\" {\n    int probe = 1\n}\n")?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz[mesh[1].usda]@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(1)));
        let probe = sdf::path("/R.probe")?;
        let dependencies = all_dependencies(&stage, &root)?;
        let entry = dependencies
            .layers
            .iter()
            .find(|layer| layer.ends_with("[mesh[1].usda]"));
        stage.layer(entry.expect("the entry's layer"))?.unwrap().edit(|edit| {
            edit.data_mut()
                .set_field(&probe, sdf::FieldKey::Default.as_str(), vt::Value::Int(42));
            Ok(())
        })?;

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(42)));
        Ok(())
    }

    /// A file named by a `file` URI whose name would read as a
    /// package-relative path is packaged under a name that does not.
    #[test]
    fn bracket_file_name_packaged() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "texture[1]", "PNG");
        let texture = ar::file_uri(&dir.path().canonicalize()?.join("texture[1]")).unwrap();
        write(
            dir.path(),
            "root.usda",
            &format!("#usda 1.0\ndef \"A\" {{\n    asset tex = @{texture}@\n}}\n"),
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert!(all_dependencies(&stage, &root)?.unresolved.is_empty());

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        assert_eq!(entries(&output).0, ["root.usda", "0/texture_1_"]);
        let packaged = Stage::open(output.to_str().unwrap())?;
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        assert_eq!(dependencies.assets.len(), 1, "{:?}", dependencies.assets);
        Ok(())
    }

    /// A root layer and the files it names whose names hold brackets a
    /// package path would read as its own are packaged under names that do
    /// not, so the package reopens with every asset.
    #[test]
    fn unmatched_brackets_packaged() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "left[.png", "PNG");
        write(dir.path(), "right].png", "PNG");
        write(
            dir.path(),
            "scene[.usda",
            "#usda 1.0
def \"A\" {
    asset l = @./left[.png@
    asset r = @./right].png@
}
",
        );
        let (root, stage) = open(dir.path(), "scene[.usda")?;
        assert!(all_dependencies(&stage, &root)?.unresolved.is_empty());

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let names = entries(&output).0;
        assert_eq!(names[0], "scene_.usda");
        assert!(names.iter().all(|name| ar::is_entry_path(name)), "{names:?}");
        let packaged = Stage::open(output.to_str().unwrap())?;
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        assert_eq!(dependencies.assets.len(), 2, "{:?}", dependencies.assets);
        assert!(matches!(
            create_usdz_package(&stage, &root, &output, Some("a[.usda")),
            Err(Error::Archive(error)) if matches!(*error, usdz::ArchiveError::InvalidEntryName { .. })
        ));
        Ok(())
    }

    /// A rebuilt package keeps its entries in the order they are stored, so
    /// its root layer stays first though its central directory lists a
    /// texture first.
    #[test]
    fn rebuild_keeps_stored_order() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut bytes = usdz::tests::package(&[
            ("first.usda", b"#usda 1.0\ndef \"R\" {\n    int probe = 1\n}\n"),
            ("tex.png", b"PNG"),
        ]);
        usdz::tests::swap_central_records(&mut bytes);
        fs::write(dir.path().join("pkg.usdz"), bytes)?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(1)));
        comment(&stage, &root, "pkg.usdz")?;

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
        let (names, texts) = nested_entries(&nested);
        assert_eq!(names, ["first.usda", "tex.png"]);
        assert!(texts["first.usda"].contains("edited"), "{}", texts["first.usda"]);
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(1)));
        Ok(())
    }

    /// A package nested in a rebuilt one keeps every entry: the edited layer
    /// the stage holds in it is re-serialized, the rest copied.
    #[test]
    fn nested_archives_kept() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut inner = ArchiveWriter::new(Cursor::new(Vec::new()));
        inner.add_layer(
            "first.usda",
            b"#usda 1.0\ndef \"A\" (\n    prepend references = @./second.usda@</B>\n)\n{\n}\n",
        )?;
        inner.add_layer("second.usda", b"#usda 1.0\ndef \"B\" {\n    int probe = 7\n}\n")?;
        inner.add_layer("tex.png", b"PNG")?;
        let inner = inner.finish()?.into_inner();
        let mut outer = ArchiveWriter::create(dir.path().join("outer.usdz"))?;
        outer.add_layer(
            "root.usda",
            b"#usda 1.0\ndef \"A\" (\n    prepend references = @./inner.usdz@</A>\n)\n{\n}\n",
        )?;
        outer.add_layer("inner.usdz", &inner)?;
        outer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./outer.usdz@</A>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(7)));
        comment(&stage, &root, "[second.usda]]")?;

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "outer.usdz[inner.usdz]");
        let (names, texts) = nested_entries(&nested);
        assert_eq!(names, ["first.usda", "second.usda", "tex.png"]);
        assert!(texts["second.usda"].contains("edited"), "{}", texts["second.usda"]);
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(7)));
        Ok(())
    }

    /// A package whose layers the stage holds unedited, nested packages
    /// included, is stored byte for byte, as C++ copies it.
    #[test]
    fn unedited_package_copied() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut inner = ArchiveWriter::new(Cursor::new(Vec::new()));
        inner.add_layer("inner.usda", b"#usda 1.0\ndef   \"I\"   {\n    int probe = 7\n}\n")?;
        let inner = inner.finish()?.into_inner();
        let mut outer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        outer.add_layer(
            "first.usda",
            b"#usda 1.0\n# kept\ndef \"R\" (\n    prepend references = @./inner.usdz@</I>\n)\n{\n}\n",
        )?;
        outer.add_layer("inner.usdz", &inner)?;
        outer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(7)));

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
        let copied = crate::sdf::layer_registry::tests::dispatcher()
            .open_asset(&ar::ResolvedPath::new(&nested))?
            .read_all()?;
        assert_eq!(copied, fs::read(dir.path().join("pkg.usdz"))?);
        Ok(())
    }

    /// A package replaced after the stage read the layer it holds inside is
    /// rebuilt from that layer, so the package written matches the stage.
    #[test]
    fn replaced_package_rebuilt() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let package = dir.path().join("pkg.usdz");
        let layer = |probe: i32| format!("#usda 1.0\ndef \"R\" {{\n    int probe = {probe}\n}}\n");
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer("first.usda", layer(1).as_bytes())?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(1)));
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer("first.usda", layer(2).as_bytes())?;
        writer.finish()?;
        let later = fs::metadata(&package)?.modified()? + Duration::from_secs(10);
        fs::File::options().write(true).open(&package)?.set_modified(later)?;

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.probe"), Some(vt::Value::Int(1)));
        Ok(())
    }

    /// An unedited layer inside a package that spells a path with `\` is
    /// re-serialized with the path respelled, so the package is rebuilt.
    #[test]
    fn unedited_backslash_rebuilt() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer(
            "first.usda",
            b"#usda 1.0\ndef \"R\" {\n    asset t = @.\\tex\\a.png@\n}\n",
        )?;
        writer.add_layer("tex/a.png", b"PNG")?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert!(stage.prim("/A")?.is_valid()?);

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
        let (names, texts) = nested_entries(&nested);
        assert_eq!(names, ["first.usda", "tex/a.png"]);
        assert!(!texts["first.usda"].contains('\\'), "{}", texts["first.usda"]);
        Ok(())
    }

    /// What a layer the stage holds inside a package names outside it is
    /// packaged into that package, and the path rewritten to reach it there.
    #[test]
    fn nested_layer_dependencies_packaged() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "textures/t.png", "PNG");
        let texture = dir.path().join("textures/t.png");
        let texture = texture.to_str().unwrap().replace('\\', "/");
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer(
            "first.usda",
            format!("#usda 1.0\ndef \"R\" {{\n    asset tex = @{texture}@\n    int probe = 1\n}}\n").as_bytes(),
        )?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(1)));

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
        let (names, texts) = nested_entries(&nested);
        assert_eq!(names, ["first.usda", "0/t.png"]);
        assert!(texts["first.usda"].contains("@0/t.png@"), "{}", texts["first.usda"]);

        let packaged = Stage::open(output.to_str().unwrap())?;
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(
            dependencies
                .assets
                .iter()
                .any(|asset| asset.ends_with("out.usdz[pkg.usdz[0/t.png]]")),
            "{:?}",
            dependencies.assets
        );
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        Ok(())
    }

    /// The layers a stage holds inside a package are discovered in
    /// identifier order, however many threads composed them: a serial
    /// traversal opens the deeper prim's entry first and a parallel one opens
    /// it last, and the files they name outside the package are numbered in
    /// the order discovery finds them.
    #[test]
    fn nested_scope_order() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer("first.usda", b"#usda 1.0\ndef \"R\" {}\n")?;
        for (entry, prim) in [("y.usda", "Y"), ("z.usda", "Z")] {
            let texture = dir.path().join(prim).join("t.png");
            write(dir.path(), &format!("{prim}/t.png"), "PNG");
            let texture = texture.to_str().unwrap().replace('\\', "/");
            writer.add_layer(
                entry,
                format!("#usda 1.0\ndef \"{prim}\" {{\n    asset tex = @{texture}@\n}}\n").as_bytes(),
            )?;
        }
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\n\
             def \"A\" {\n    def \"X\" (references = @./pkg.usdz[z.usda]@</Z>) {}\n}\n\
             def \"B\" (references = @./pkg.usdz[y.usda]@</Y>) {}\n",
        );
        for threads in [1, 2, 8] {
            let texts = crate::tf::par::tests::on_threads(threads, || {
                let (root, stage) = open(dir.path(), "root.usda")?;
                stage.traverse(crate::usd::PrimPredicate::DEFAULT, |_| {})?;
                let output = dir.path().join(format!("out{threads}.usdz"));
                create_usdz_package(&stage, &root, &output, None)?;
                let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
                Ok(nested_entries(&nested).1)
            })?;
            assert!(
                texts["y.usda"].contains("@0/t.png@"),
                "{threads} threads: {}",
                texts["y.usda"]
            );
            assert!(
                texts["z.usda"].contains("@1/t.png@"),
                "{threads} threads: {}",
                texts["z.usda"]
            );
        }
        Ok(())
    }

    /// A file packaged into a rebuilt package takes an entry none of the
    /// package's own entries has, including those the stage holds no layer
    /// for.
    #[test]
    fn nested_entry_names_reserved() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "textures/extra.png", "NEW");
        let texture = dir.path().join("textures/extra.png");
        let texture = texture.to_str().unwrap().replace('\\', "/");
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer(
            "first.usda",
            format!("#usda 1.0\ndef \"R\" {{\n    asset tex = @{texture}@\n    int probe = 1\n}}\n").as_bytes(),
        )?;
        writer.add_layer("0/extra.png", b"EXISTING")?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(1)));

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
        let (names, texts) = nested_entries(&nested);
        assert_eq!(names, ["first.usda", "0/extra.png", "1/extra.png"]);
        assert!(texts["first.usda"].contains("@1/extra.png@"), "{}", texts["first.usda"]);
        Ok(())
    }

    /// A missing asset named by a layer the stage holds two packages deep
    /// fails the package like one named at the top.
    #[test]
    fn deep_missing_asset_fails() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut inner = ArchiveWriter::new(Cursor::new(Vec::new()));
        inner.add_layer(
            "first.usda",
            b"#usda 1.0\ndef \"A\" {\n    asset t = @./missing.png@\n    int probe = 7\n}\n",
        )?;
        let inner = inner.finish()?.into_inner();
        let mut outer = ArchiveWriter::create(dir.path().join("outer.usdz"))?;
        outer.add_layer(
            "root.usda",
            b"#usda 1.0\ndef \"A\" (\n    prepend references = @./inner.usdz@</A>\n)\n{\n}\n",
        )?;
        outer.add_layer("inner.usdz", &inner)?;
        outer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./outer.usdz@</A>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.probe"), Some(vt::Value::Int(7)));

        let output = dir.path().join("out.usdz");
        let error = create_usdz_package(&stage, &root, &output, None).unwrap_err();
        assert!(
            matches!(&error, Error::UnresolvedAsset(path) if path.ends_with("outer.usdz[inner.usdz[missing.png]]")),
            "{error}"
        );
        assert!(!output.exists());
        Ok(())
    }

    /// An absolute path into the very package a layer the stage holds is in
    /// names the original archive. It is rewritten to reach the entry inside
    /// the packaged copy, a file or a package nested there alike, and the
    /// original can then go.
    #[test]
    fn absolute_packaged_paths_rewritten() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let package = dir.path().join("pkg.usdz");
        let absolute = package.to_str().unwrap().replace('\\', "/");
        let mut inner = ArchiveWriter::new(Cursor::new(Vec::new()));
        inner.add_layer("a.usda", b"#usda 1.0\ndef \"B\" {\n    int deep = 9\n}\n")?;
        let inner = inner.finish()?.into_inner();
        let mut writer = ArchiveWriter::create(&package)?;
        writer.add_layer(
            "first.usda",
            format!(
                "#usda 1.0\ndef \"R\" (\n    prepend references = @{absolute}[inner.usdz[a.usda]]@</B>\n)\n{{\n    asset tex = @{absolute}[tex.png]@\n    int probe = 1\n}}\n"
            )
            .as_bytes(),
        )?;
        writer.add_layer("inner.usdz", &inner)?;
        writer.add_layer("tex.png", b"PNG")?;
        writer.finish()?;
        write(
            dir.path(),
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    prepend references = @./pkg.usdz@</R>\n)\n{\n}\n",
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        assert_eq!(attribute_value(&stage, "/A.deep"), Some(vt::Value::Int(9)));

        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        fs::rename(&package, dir.path().join("moved.usdz"))?;
        let nested = ar::join_package_relative_path(output.to_str().unwrap(), "pkg.usdz");
        let (names, texts) = nested_entries(&nested);
        assert_eq!(names, ["first.usda", "inner.usdz", "tex.png"]);
        assert!(
            texts["first.usda"].contains("@inner.usdz[a.usda]@"),
            "{}",
            texts["first.usda"]
        );
        assert!(texts["first.usda"].contains("@tex.png@"), "{}", texts["first.usda"]);

        let packaged = Stage::open(output.to_str().unwrap())?;
        assert_eq!(attribute_value(&packaged, "/A.deep"), Some(vt::Value::Int(9)));
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        Ok(())
    }

    /// A texture authored with `\` separators is packaged and still resolves
    /// from the package: a search path moves to a numbered directory, and a
    /// `.\` path keeps its place under the entry name its `/` spelling has.
    #[test]
    fn backslash_paths_packaged() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let base = dir.path();
        write(
            base,
            "scene/root.usda",
            "#usda 1.0\ndef \"T\"\n{\n    asset search = @tex\\stone.png@\n    asset kept = @.\\tex\\wood.png@\n}\n",
        );
        write(base, "scene/tex/stone.png", "PNG");
        write(base, "scene/tex/wood.png", "PNG");

        let (root, stage) = open(base, "scene/root.usda")?;
        let dependencies = all_dependencies(&stage, &root)?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        for texture in ["stone.png", "wood.png"] {
            let expected = fs::canonicalize(base.join("scene/tex").join(texture))?;
            assert!(
                dependencies.assets.iter().any(|asset| Path::new(asset) == expected),
                "{texture}: {:?}",
                dependencies.assets
            );
        }

        let output = base.join("out.usdz");
        let skipped = create_usdz_package(&stage, &root, &output, None)?;
        assert!(skipped.is_empty(), "{skipped:?}");
        let (names, texts) = entries(&output);
        assert_eq!(names, ["root.usda", "tex/wood.png", "0/stone.png"]);
        let root_text = &texts["root.usda"];
        assert!(root_text.contains("@tex/wood.png@"), "{root_text}");
        assert!(!root_text.contains('\\'), "{root_text}");

        let packaged = Stage::open(output.to_str().unwrap())?;
        for (attribute, entry) in [
            ("/T.search", "out.usdz[0/stone.png]"),
            ("/T.kept", "out.usdz[tex/wood.png]"),
        ] {
            let asset = attribute_value(&packaged, attribute)
                .and_then(|value| value.try_as_asset_path())
                .expect("an asset value");
            let resolved = asset.resolved_path().expect("the packaged texture resolves");
            assert!(resolved.ends_with(entry), "{attribute}: {resolved}");
        }
        Ok(())
    }

    /// A path into a package with `\` in its packaged part is rewritten to
    /// the entry name it reaches, and resolves from the new package.
    #[test]
    fn backslash_packaged_part() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let base = dir.path();
        write(
            base,
            "scene/root.usda",
            "#usda 1.0\ndef \"T\"\n{\n    asset tex = @./model.usdz[tex\\stone.png]@\n}\n",
        );
        let mut model = ArchiveWriter::create(base.join("scene/model.usdz"))?;
        model.add_layer("model.usda", b"#usda 1.0\ndef \"M\" {\n}\n")?;
        model.add_layer("tex/stone.png", b"PNG")?;
        model.finish()?;

        let (root, stage) = open(base, "scene/root.usda")?;
        let output = base.join("out.usdz");
        let skipped = create_usdz_package(&stage, &root, &output, None)?;
        assert!(skipped.is_empty(), "{skipped:?}");
        let (names, texts) = entries(&output);
        assert_eq!(names, ["root.usda", "model.usdz"]);
        let root_text = &texts["root.usda"];
        assert!(root_text.contains("@model.usdz[tex/stone.png]@"), "{root_text}");

        let packaged = Stage::open(output.to_str().unwrap())?;
        let asset = attribute_value(&packaged, "/T.tex")
            .and_then(|value| value.try_as_asset_path())
            .expect("an asset value");
        let resolved = asset.resolved_path().expect("the packaged texture resolves");
        assert!(resolved.ends_with("out.usdz[model.usdz[tex/stone.png]]"), "{resolved}");
        Ok(())
    }

    #[test]
    fn kept_entry_either_separator() {
        assert_eq!(kept_entry("root.usda", r".\tex\a.png").as_deref(), Some("tex/a.png"));
        assert_eq!(kept_entry("sub/a.usda", r"..\tex\a.png").as_deref(), Some("tex/a.png"));
        assert_eq!(kept_entry("sub/a.usda", "./b/../c.usda").as_deref(), Some("sub/c.usda"));
        assert_eq!(kept_entry("root.usda", r"..\out.png"), None, "leads out of the package");
        assert_eq!(kept_entry("root.usda", r"tex\a.png"), None, "a search path");
    }

    /// A packaged path is checked whole: a missing packaged layer is left out
    /// and reported, a missing packaged asset fails the package.
    #[test]
    fn missing_packaged_entry() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut package = ArchiveWriter::create(dir.path().join("assets.usdz"))?;
        package.add_layer("a.usda", b"#usda 1.0\ndef \"A\" {\n}\n")?;
        package.finish()?;
        for (root, missing, layer) in [
            (
                "#usda 1.0\ndef \"A\" (\n    prepend references = @./assets.usdz[missing.usda]@\n)\n{\n}\n",
                "assets.usdz[missing.usda]",
                true,
            ),
            (
                "#usda 1.0\ndef \"A\" {\n    asset t = @./assets.usdz[missing.png]@\n}\n",
                "assets.usdz[missing.png]",
                false,
            ),
            (
                "#usda 1.0\ndef \"A\" (\n    prepend references = @./assets.usdz[a.usda]@\n)\n{\n    asset t = @./assets.usdz[missing.png]@\n}\n",
                "assets.usdz[missing.png]",
                false,
            ),
        ] {
            write(dir.path(), "root.usda", root);
            let (root, stage) = open(dir.path(), "root.usda")?;
            let result = create_usdz_package(&stage, &root, dir.path().join("out.usdz"), None);
            if layer {
                let skipped = result?;
                assert_eq!(skipped.len(), 1, "{skipped:?}");
                assert!(skipped[0].ends_with(missing), "{skipped:?}");
            } else {
                let error = result.unwrap_err();
                assert!(
                    matches!(&error, Error::UnresolvedAsset(path) if path.ends_with(missing)),
                    "{error}"
                );
            }
        }
        Ok(())
    }

    /// A UDIM path spelled as a `file` URI packages each of its tiles,
    /// however the URI escapes the name: the tiles are matched against the
    /// path as its identifier spells it.
    #[test]
    fn udim_file_uri_packaged() -> Result<()> {
        let dir = tempfile::tempdir()?;
        for number in [1001, 1002] {
            write(dir.path(), &format!("tex/body.{number} color raw.png"), "PNG");
        }
        let base = ar::file_uri(&dir.path().join("tex").canonicalize()?).expect("the directory has a URI");
        write(
            dir.path(),
            "root.usda",
            &format!("#usda 1.0\ndef \"A\" {{\n    asset t = @{base}/body.<UDIM>%20%63olor raw.png@\n}}\n"),
        );
        let (root, stage) = open(dir.path(), "root.usda")?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let (names, _) = entries(&output);
        for number in [1001, 1002] {
            let tile = format!("body.{number} color raw.png");
            assert!(names.iter().any(|name| name.ends_with(&tile)), "{tile} in {names:?}");
        }
        Ok(())
    }

    /// A UDIM path's tiles are packaged, kept beside the layer or moved with
    /// their directory, and the path follows them with its pattern in place.
    /// A tile the layer also names on its own has the one entry.
    #[test]
    fn udim_tiles_packaged() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(
            dir.path(),
            "scene/root.usda",
            "#usda 1.0\ndef \"A\" {\n    asset t = @./tex.<UDIM>.png@\n    asset o = @../outside/o.<UDIM>.png@\n    asset first = @../outside/o.1001.png@\n}\n",
        );
        for name in [
            "scene/tex.1001.png",
            "scene/tex.1002.png",
            "outside/o.1001.png",
            "outside/o.1003.png",
        ] {
            write(dir.path(), name, "PNG");
        }
        let (root, stage) = open(dir.path(), "scene/root.usda")?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let (names, texts) = entries(&output);
        assert_eq!(
            names,
            [
                "root.usda",
                "0/o.1001.png",
                "0/o.1003.png",
                "tex.1001.png",
                "tex.1002.png"
            ]
        );
        for expected in ["@./tex.<UDIM>.png@", "@0/o.<UDIM>.png@", "@0/o.1001.png@"] {
            assert!(texts["root.usda"].contains(expected), "{}", texts["root.usda"]);
        }

        let packaged = Stage::open(output.to_str().unwrap())?;
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        assert_eq!(dependencies.assets.len(), 4);
        Ok(())
    }
    /// A set spelled through `..` and a plain asset beside its tiles are
    /// numbered into one directory.
    #[test]
    fn udim_set_shares_directory() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(
            dir.path(),
            "scene/root.usda",
            "#usda 1.0\ndef \"A\" {\n    asset other = @../outside/other.png@\n    asset o = @../outside/o.<UDIM>.png@\n}\n",
        );
        for name in ["outside/other.png", "outside/o.1001.png", "outside/o.1003.png"] {
            write(dir.path(), name, "PNG");
        }
        let (root, stage) = open(dir.path(), "scene/root.usda")?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let (names, texts) = entries(&output);
        assert_eq!(names, ["root.usda", "0/o.1001.png", "0/o.1003.png", "0/other.png"]);
        assert!(
            texts["root.usda"].contains("@0/o.<UDIM>.png@"),
            "{}",
            texts["root.usda"]
        );
        Ok(())
    }

    /// A UDIM set inside a package names the package, carried whole, and
    /// the path to the set is rewritten to it.
    #[test]
    fn udim_set_in_package() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = ArchiveWriter::create(dir.path().join("pkg.usdz"))?;
        writer.add_layer("tex.1001.png", b"PNG")?;
        writer.add_layer("tex.1002.png", b"PNG")?;
        writer.finish()?;
        write(
            dir.path(),
            "scene/root.usda",
            "#usda 1.0\ndef \"A\" {\n    asset t = @../pkg.usdz[tex.<UDIM>.png]@\n}\n",
        );
        let (root, stage) = open(dir.path(), "scene/root.usda")?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let (names, texts) = entries(&output);
        assert_eq!(names, ["root.usda", "0/pkg.usdz"]);
        assert!(
            texts["root.usda"].contains("@0/pkg.usdz[tex.<UDIM>.png]@"),
            "{}",
            texts["root.usda"]
        );

        let packaged = Stage::open(output.to_str().unwrap())?;
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        assert_eq!(dependencies.assets.len(), 2, "{:?}", dependencies.assets);
        Ok(())
    }

    /// A tile the layer names on its own before its set, placed elsewhere by
    /// then, moves under the set.
    #[test]
    fn udim_tile_follows_set() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let absolute = dir
            .path()
            .join("scene/tex.1001.png")
            .to_str()
            .unwrap()
            .replace('\\', "/");
        write(
            dir.path(),
            "scene/root.usda",
            &format!("#usda 1.0\ndef \"A\" {{\n    asset first = @{absolute}@\n    asset t = @./tex.<UDIM>.png@\n}}\n"),
        );
        for name in ["scene/tex.1001.png", "scene/tex.1002.png"] {
            write(dir.path(), name, "PNG");
        }
        let (root, stage) = open(dir.path(), "scene/root.usda")?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let (names, texts) = entries(&output);
        assert_eq!(names, ["root.usda", "tex.1001.png", "tex.1002.png"]);
        for expected in ["@tex.1001.png@", "@./tex.<UDIM>.png@"] {
            assert!(texts["root.usda"].contains(expected), "{}", texts["root.usda"]);
        }

        let packaged = Stage::open(output.to_str().unwrap())?;
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        Ok(())
    }

    /// A pattern in a directory keeps its place in the name a moved set takes.
    #[test]
    fn udim_directory_pattern_packaged() -> Result<()> {
        let dir = tempfile::tempdir()?;
        write(
            dir.path(),
            "scene/root.usda",
            "#usda 1.0\ndef \"A\" {\n    asset d = @../textures/<UDIM>/diffuse.png@\n}\n",
        );
        for name in ["textures/1001/diffuse.png", "textures/1002/diffuse.png"] {
            write(dir.path(), name, "PNG");
        }
        let (root, stage) = open(dir.path(), "scene/root.usda")?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let (names, texts) = entries(&output);
        assert_eq!(names, ["root.usda", "0/1001/diffuse.png", "0/1002/diffuse.png"]);
        assert!(
            texts["root.usda"].contains("@0/<UDIM>/diffuse.png@"),
            "{}",
            texts["root.usda"]
        );

        let packaged = Stage::open(output.to_str().unwrap())?;
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        Ok(())
    }
    /// Two sets sharing a tile: the set placed first keeps it, and the other
    /// stores it again under its own name.
    #[test]
    fn udim_sets_share_tile() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let absolute = dir
            .path()
            .join("scene/tex.1001.<UDIM>.png")
            .to_str()
            .unwrap()
            .replace('\\', "/");
        write(
            dir.path(),
            "scene/root.usda",
            &format!(
                "#usda 1.0\ndef \"A\" {{\n    asset a = @./tex.<UDIM>.1001.png@\n    asset b = @{absolute}@\n}}\n"
            ),
        );
        for name in [
            "scene/tex.1001.1001.png",
            "scene/tex.1002.1001.png",
            "scene/tex.1001.1002.png",
        ] {
            write(dir.path(), name, "PNG");
        }
        let (root, stage) = open(dir.path(), "scene/root.usda")?;
        let output = dir.path().join("out.usdz");
        create_usdz_package(&stage, &root, &output, None)?;
        let (names, texts) = entries(&output);
        assert_eq!(
            names,
            [
                "root.usda",
                "tex.1001.1001.png",
                "tex.1002.1001.png",
                "0/tex.1001.1002.png",
                "0/tex.1001.1001.png",
            ]
        );
        for expected in ["@./tex.<UDIM>.1001.png@", "@0/tex.1001.<UDIM>.png@"] {
            assert!(texts["root.usda"].contains(expected), "{}", texts["root.usda"]);
        }

        let packaged = Stage::open(output.to_str().unwrap())?;
        let dependencies = all_dependencies(&packaged, output.to_str().unwrap())?;
        assert!(dependencies.unresolved.is_empty(), "{:?}", dependencies.unresolved);
        assert_eq!(dependencies.assets.len(), 4);
        Ok(())
    }
}
