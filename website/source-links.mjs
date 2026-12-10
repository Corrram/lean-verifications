// doc-gen4 takes the location of a source file either from git (its default) or,
// with DOCGEN_SRC=file, from the file system. The publication workflow uses the
// second, which needs no git process inside the documentation build, and this
// module turns those `file://` locations into the GitHub permalinks that the
// default would have produced: the pinned revision for a dependency, the commit
// being published for this repository.

/**
 * `packages`: the entries of a Lake manifest. Those without `url` and `rev` are skipped,
 * and a name is matched against the package's folder under `.lake/packages`.
 */
export function sourceLinkRewriter({ root, repo, sha, packages }) {
  const pinned = new Map(packages.filter((p) => p.url && p.rev)
    .map((p) => [p.name.replace(/[«»]/g, ''), `${p.url.replace(/\.git$/, '').replace(/\/$/, '')}/blob/${p.rev}/`]));
  const inPackage = /file:\/\/[^"'<>\s]*?\/\.lake\/packages\/([^/"'<>\s]+)\//g;
  const literal = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const own = new RegExp(`file://${literal(root.replace(/\\/g, '/').replace(/\/$/, ''))}/(?!\\.lake/packages/)`, 'g');
  const here = `${repo.replace(/\/$/, '')}/blob/${sha}/`;
  return (text) => (text.includes('file://')
    ? text.replace(inPackage, (location, name) => pinned.get(name) ?? location).replace(own, here)
    : text);
}
