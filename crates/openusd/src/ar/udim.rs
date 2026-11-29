//! UDIM texture paths (C++ `UsdShadeUdimUtils`): a path standing for a set of
//! tiles, and the tiles a resolver finds for it.

use super::*;

/// The tile numbers a UDIM path stands for.
const UDIM_TILES: RangeInclusive<u16> = 1001..=1100;

/// What a UDIM path carries in place of a tile number.
pub(super) const UDIM_PATTERN: &str = "<UDIM>";

/// The digits of a tile number.
const UDIM_TILE_DIGITS: usize = 4;

/// A texture path naming a set of UDIM tiles, `<prefix><UDIM><suffix>`,
/// which stands for the tiles `1001` to `1100` (C++ `UsdShadeUdimUtils`). A
/// tile's own path has its number where the pattern is: `tex.<UDIM>.exr`
/// stands for `tex.1001.exr`, `tex.1002.exr` and so on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UdimPath {
    prefix: String,
    suffix: String,
}

/// A tile of a [`UdimPath`] a resolver found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UdimTile {
    /// The tile's number, `1001` to `1100`.
    pub number: u16,
    /// Where the tile resolved.
    pub path: ResolvedPath,
}

impl UdimPath {
    /// Split `path` at its `<UDIM>` pattern, `None` where it carries none
    /// (C++ `IsUdimIdentifier`). A path that is only the pattern names
    /// nothing and is `None` too.
    pub fn parse(path: &str) -> Option<Self> {
        let (prefix, suffix) = path.split_once(UDIM_PATTERN)?;
        if prefix.is_empty() && suffix.is_empty() {
            return None;
        }
        Some(Self {
            prefix: prefix.to_owned(),
            suffix: suffix.to_owned(),
        })
    }

    /// The path of tile `number`: the pattern replaced by it (C++
    /// `ReplaceUdimPattern`).
    pub fn tile(&self, number: u16) -> String {
        format!("{}{number}{}", self.prefix, self.suffix)
    }

    /// The path up to the pattern.
    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    /// Every tile `resolver` finds, in tile order, each probed as the path of
    /// its number, passed through `anchored` where one is given: the way the
    /// authoring layer anchors the relative asset paths it authors (C++
    /// `ResolveUdimTilePaths`, which anchors through
    /// `SdfComputeAssetPathRelativeToLayer`). `anchored` anchors through
    /// `resolver`, as [`Layer::absolute_path`](crate::sdf::Layer::absolute_path)
    /// does for a layer read through that resolver. The probes share one
    /// cache scope. A packaged set opens its package once.
    ///
    /// TODO(perf): a hundred probes, each a resolution and, anchored, an
    /// identifier. A `Resolver` method listing the names under a prefix,
    /// defaulted to this loop and answered by `DefaultResolver` with one
    /// directory read, would find the tiles in one call.
    pub fn resolve_tiles(
        &self,
        resolver: ResolverView<'_>,
        anchored: Option<&dyn Fn(&str) -> String>,
    ) -> Vec<UdimTile> {
        let _scope = CacheScope::begin();
        self.tiles(resolver, anchored).collect()
    }

    /// The path in resolved form: the first tile's resolved path with the
    /// pattern put back where its number is, inside the packaged part where
    /// a plain path resolved into a package (C++ `ResolveUdimPath`). Each
    /// tile is probed as [`resolve_tiles`](Self::resolve_tiles) probes it,
    /// through `anchored` where one is given. The resolved path is matched
    /// against the path as its identifier spells it, else as authored. `None`
    /// where no tile resolves, or where the first tile's resolved path ends
    /// with neither suffix.
    pub fn resolve(&self, resolver: ResolverView<'_>, anchored: Option<&dyn Fn(&str) -> String>) -> Option<String> {
        let _scope = CacheScope::begin();
        let first = self.tiles(resolver, anchored).next()?;
        self.identified_pattern(&self.identified(resolver, anchored), first.path.as_str())
    }

    /// The path as its identifier spells it, through `anchored` where one is
    /// given, with the pattern in place: the spelling an identified or
    /// resolved tile path ends with, where a resolver normalizes it (a
    /// `file` URI's escapes). The path itself where the identifier has no
    /// pattern.
    pub(crate) fn identified(&self, resolver: ResolverView<'_>, anchored: Option<&dyn Fn(&str) -> String>) -> Self {
        let pattern = format!("{}{UDIM_PATTERN}{}", self.prefix, self.suffix);
        let identifier = match anchored {
            Some(anchored) => anchored(&pattern),
            None => resolver.create_identifier(&pattern, None),
        };
        Self::parse(&identifier).unwrap_or_else(|| self.clone())
    }

    /// [`with_pattern`](Self::with_pattern) through the path as `identified`
    /// spells it ([`identified`](Self::identified)), else as authored: a
    /// resolver may spell an identified or resolved tile path either way (a
    /// `file` URI with its escapes normalized, a location with no query the
    /// identifier carries).
    pub(crate) fn identified_pattern(&self, identified: &Self, tile_path: &str) -> Option<String> {
        identified
            .with_pattern(tile_path)
            .or_else(|| self.with_pattern(tile_path))
    }

    /// `tile_path`, the path of one tile, with the pattern put back where
    /// its number is, inside however many packages the path leads into;
    /// `None` where the path does not end with the suffix preceded by a tile
    /// number. The suffix matches across separators, and the path keeps its
    /// own.
    pub fn with_pattern(&self, tile_path: &str) -> Option<String> {
        self.pattern_of(tile_path).or_else(|| {
            let (package, inner) = split_package_relative_path_outer(tile_path)?;
            Some(join_package_relative_path(&package, &self.with_pattern(&inner)?))
        })
    }

    /// [`with_pattern`](Self::with_pattern) for a path leading into no
    /// package.
    fn pattern_of(&self, tile_path: &str) -> Option<String> {
        let (numbered, suffix) = tile_path.split_at_checked(tile_path.len().checked_sub(self.suffix.len())?)?;
        let same_but_separators = suffix.chars().zip(self.suffix.chars()).all(|(found, expected)| {
            found == expected || (SEPARATORS.contains(&found) && SEPARATORS.contains(&expected))
        });
        if suffix.chars().count() != self.suffix.chars().count() || !same_but_separators {
            return None;
        }
        let (prefix, number) = numbered.split_at_checked(numbered.len().checked_sub(UDIM_TILE_DIGITS)?)?;
        number
            .bytes()
            .all(|byte| byte.is_ascii_digit())
            .then(|| format!("{prefix}{UDIM_PATTERN}{suffix}"))
    }

    /// The tiles `resolver` finds, probed in tile order as the iterator is
    /// driven, each as [`resolve_tiles`](Self::resolve_tiles) finds it, under
    /// the caller's cache scope.
    pub fn tiles<'a>(
        &'a self,
        resolver: ResolverView<'a>,
        anchored: Option<&'a dyn Fn(&str) -> String>,
    ) -> impl Iterator<Item = UdimTile> + 'a {
        UDIM_TILES.filter_map(move |number| {
            let tile = self.tile(number);
            let asset_path = match anchored {
                Some(anchored) => anchored(&tile),
                None => tile,
            };
            let path = resolver.resolve(&asset_path)?;
            Some(UdimTile { number, path })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::sdf::layer_registry::tests::dispatcher;
    use crate::sdf::usdz;

    use crate::ar::tests::*;

    /// The fixture of the C++ `testUsdShadeUdimUtils` test: tiles in two
    /// spellings, a packaged set, and tiles past `1100` for the bound to
    /// leave out, resolved as a layer beside them would resolve them.
    struct UdimFixture {
        _dir: tempfile::TempDir,
        resolver: Dispatcher,
        anchor: ResolvedPath,
    }

    impl UdimFixture {
        fn new() -> Self {
            let dir = tempfile::tempdir().unwrap();
            for name in [
                "style_a.1001.exr",
                "style_a.1011.exr",
                "style_a.1101.exr",
                "style_b_1002.exr",
                "style_b_1021.exr",
                "style_b_1201.exr",
            ] {
                fs::write(dir.path().join(name), b"tile").unwrap();
            }
            let mut package = usdz::ArchiveWriter::create(dir.path().join("udims.usdz")).unwrap();
            package.add_layer("udims.usda", b"#usda 1.0\n").unwrap();
            for number in 1001..=1003 {
                package
                    .add_layer(&format!("udim_tex_{number}_.foo.bar.baz"), b"tile")
                    .unwrap();
            }
            package.finish().unwrap();
            let anchor = location(dir.path().join("layer.usda"));
            Self {
                _dir: dir,
                resolver: dispatcher(),
                anchor,
            }
        }

        /// Where `path`, anchored beside the tiles, resolves.
        fn at(&self, path: &str) -> ResolvedPath {
            self.resolver
                .resolve(&self.anchored(path), ResolverContext::empty())
                .expect(path)
        }

        /// `tile` anchored beside the tiles.
        fn anchored(&self, tile: &str) -> String {
            self.resolver
                .create_identifier(tile, Some(&self.anchor), ResolverContext::empty())
        }

        /// The tiles of the UDIM path `path`.
        fn tiles(&self, path: &str) -> Vec<UdimTile> {
            UdimPath::parse(path).expect("a UDIM path").resolve_tiles(
                ResolverView::new(&self.resolver, ResolverContext::empty()),
                Some(&|tile: &str| self.anchored(tile)),
            )
        }

        /// The UDIM path `path` in resolved form.
        fn resolved(&self, path: &str) -> Option<String> {
            UdimPath::parse(path).expect("a UDIM path").resolve(
                ResolverView::new(&self.resolver, ResolverContext::empty()),
                Some(&|tile: &str| self.anchored(tile)),
            )
        }

        /// Where the tile `tile` resolves, with its last `number` replaced by
        /// the pattern.
        fn pattern_at(&self, tile: &str, number: &str) -> String {
            let path = self.at(tile);
            let (prefix, suffix) = path.as_str().rsplit_once(number).unwrap();
            format!("{prefix}<UDIM>{suffix}")
        }
    }

    #[test]
    fn udim_parse_and_tile() {
        let udim = UdimPath::parse("style_a.<UDIM>.exr").expect("a UDIM path");
        assert_eq!(udim.tile(1011), "style_a.1011.exr");
        assert_eq!(UdimPath::parse("style_z.exr"), None);
        assert_eq!(UdimPath::parse("<UDIM>"), None);
        assert_eq!(
            udim.pattern_of("/x/style_a.1001.exr").as_deref(),
            Some("/x/style_a.<UDIM>.exr")
        );
        assert_eq!(udim.pattern_of("/x/style_a.exr"), None);
        assert_eq!(udim.pattern_of("/x/style_a.abcd.exr"), None);

        // A pattern in a directory matches a tile path spelled either way.
        let directory = UdimPath::parse("../textures/<UDIM>/diffuse.png").expect("a UDIM path");
        assert_eq!(
            directory.pattern_of(r"C:\x\textures\1001\diffuse.png").as_deref(),
            Some(r"C:\x\textures\<UDIM>\diffuse.png")
        );
        assert_eq!(
            directory.pattern_of("/x/textures/1001/diffuse.png").as_deref(),
            Some("/x/textures/<UDIM>/diffuse.png")
        );
    }

    #[test]
    fn udim_tiles_resolve() {
        let fixture = UdimFixture::new();
        let tile = |number, path| UdimTile {
            number,
            path: fixture.at(path),
        };
        assert_eq!(
            fixture.tiles("./style_a.<UDIM>.exr"),
            [tile(1001, "./style_a.1001.exr"), tile(1011, "./style_a.1011.exr")]
        );
        assert_eq!(
            fixture.tiles("./style_b_<UDIM>.exr"),
            [tile(1002, "./style_b_1002.exr"), tile(1021, "./style_b_1021.exr")]
        );
        assert_eq!(
            fixture.tiles("udims.usdz[udim_tex_<UDIM>_.foo.bar.baz]"),
            [
                tile(1001, "udims.usdz[udim_tex_1001_.foo.bar.baz]"),
                tile(1002, "udims.usdz[udim_tex_1002_.foo.bar.baz]"),
                tile(1003, "udims.usdz[udim_tex_1003_.foo.bar.baz]"),
            ]
        );
        assert!(fixture.tiles("./missing.<UDIM>.exr").is_empty());
    }

    /// Each tile is probed as the anchoring closure spells it, so a closure
    /// that places tiles inside a package finds the package's tiles.
    #[test]
    fn udim_tiles_in_package() {
        let fixture = UdimFixture::new();
        let package = fixture.at("udims.usdz").as_str().to_owned();
        let anchored = |tile: &str| join_package_relative_path(&package, tile);
        let tiles = UdimPath::parse("udim_tex_<UDIM>_.foo.bar.baz")
            .expect("a UDIM path")
            .resolve_tiles(
                ResolverView::new(&fixture.resolver, ResolverContext::empty()),
                Some(&anchored),
            );
        let tile = |number| UdimTile {
            number,
            path: fixture.at(&format!("udims.usdz[udim_tex_{number}_.foo.bar.baz]")),
        };
        assert_eq!(tiles, [tile(1001), tile(1002), tile(1003)]);
    }

    #[test]
    fn udim_path_resolves() {
        let fixture = UdimFixture::new();
        assert_eq!(
            fixture.resolved("./style_a.<UDIM>.exr"),
            Some(fixture.pattern_at("./style_a.1001.exr", "1001"))
        );
        assert_eq!(
            fixture.resolved("./style_b_<UDIM>.exr"),
            Some(fixture.pattern_at("./style_b_1002.exr", "1002"))
        );
        assert_eq!(
            fixture.resolved("udims.usdz[udim_tex_<UDIM>_.foo.bar.baz]"),
            Some(fixture.pattern_at("udims.usdz[udim_tex_1001_.foo.bar.baz]", "1001"))
        );
        assert_eq!(fixture.resolved("./missing.<UDIM>.exr"), None);
    }

    /// A UDIM path resolves where its resolved tile ends with the suffix as
    /// authored, though the identifier spells it with a query.
    #[test]
    fn udim_query_identifier() {
        let udim = UdimPath::parse("tex/a.<UDIM>.png").unwrap();
        let anchored: &dyn Fn(&str) -> String = &|path| Revised.create_identifier(path, None, ResolverContext::empty());
        assert_eq!(
            udim.resolve(ResolverView::new(&Revised, ResolverContext::empty()), Some(anchored))
                .as_deref(),
            Some("tex/a.<UDIM>.png")
        );
    }

    /// A set authored as a path into a package, resolved inside another,
    /// takes the pattern back at the depth it was authored at.
    #[test]
    fn udim_pattern_nested() {
        let udim = UdimPath::parse("p.usdz[t.<UDIM>.png]").expect("a UDIM path");
        assert_eq!(
            udim.with_pattern("o.usdz[p.usdz[t.1001.png]]").as_deref(),
            Some("o.usdz[p.usdz[t.<UDIM>.png]]")
        );
        assert_eq!(
            udim.with_pattern("p.usdz[t.1001.png]").as_deref(),
            Some("p.usdz[t.<UDIM>.png]")
        );
        assert_eq!(udim.with_pattern("o.usdz[p.usdz[t.png]]"), None);
    }

    /// A plain path whose tiles resolve into a nested package keeps the
    /// pattern inside the innermost one.
    #[test]
    fn udim_nested_package() {
        struct Nested;

        impl Resolver for Nested {
            fn create_identifier(
                &self,
                asset_path: &str,
                _anchor: Option<&ResolvedPath>,
                _context: &ResolverContext,
            ) -> String {
                asset_path.to_string()
            }

            fn resolve(&self, asset_path: &str, _context: &ResolverContext) -> Option<ResolvedPath> {
                asset_path
                    .starts_with("t.100")
                    .then(|| ResolvedPath::new(format!("outer.usdz[inner.usdz[{asset_path}]]")))
            }

            fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
                self.resolve(asset_path, ResolverContext::empty())
            }

            fn open_asset(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
                Err(io::Error::other("nothing to open"))
            }

            fn open_asset_for_write(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
                Err(io::ErrorKind::Unsupported.into())
            }
        }

        let udim = UdimPath::parse("t.<UDIM>.exr").expect("a UDIM path");
        assert_eq!(
            udim.resolve(ResolverView::new(&Nested, ResolverContext::empty()), None)
                .as_deref(),
            Some("outer.usdz[inner.usdz[t.<UDIM>.exr]]")
        );
    }
}
