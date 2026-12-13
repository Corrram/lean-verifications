// Where the site takes Leanify's reader from (its folder `reader/`: the pages of a
// certified article and their client side).
//
// The reader is the one of the revision of Leanify that makes the certificates: the
// package `leanify` of `lake-manifest.json`. It is fetched into
// `website/.leanify-reader/`, where it finds the site's KaTeX. The reader only reads
// reports, so it can also be newer than that revision: a file `leanify-reader.json`,
// `{url, rev}`, names another one. `LEANIFY_READER` names a folder to use in their
// place (a working copy of Leanify).
import fs from 'node:fs';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const pinFile = path.join(here, 'leanify-reader.json');
const manifest = path.join(here, '..', 'lake-manifest.json');

/** The revision of Leanify that the Lean package is pinned at, `{url, rev}`. */
export function packagePin() {
  const entry = JSON.parse(fs.readFileSync(manifest, 'utf8')).packages.find(p => p.name === 'leanify');
  if (!entry) throw new Error('lake-manifest.json has no package leanify');
  return {url: entry.url.replace(/\.git$/, ''), rev: entry.rev};
}

/** The pin of the reader, `{url, rev}`: its own file, or else that of the Lean package. */
export const readerPin = () => fs.existsSync(pinFile) ? JSON.parse(fs.readFileSync(pinFile, 'utf8')) : packagePin();

/** Fetch the pinned revision of the reader, unless it is there. Returns its folder. */
export function fetchReader({log = console.log} = {}) {
  const pin = readerPin();
  if (!/^https:\/\/github\.com\/[\w.-]+\/[\w.-]+$/.test(pin.url) || !/^[0-9a-f]{40}$/.test(pin.rev)) throw new Error('The pin of the reader: expected {url, rev} with a GitHub address and a full commit');
  const folder = path.join(here, '.leanify-reader');
  const git = (...args) => execFileSync('git', ['-C', folder, ...args], {encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe']}).trim();
  const at = () => { try { return git('rev-parse', 'HEAD'); } catch { return ''; } };
  if (!fs.existsSync(path.join(folder, '.git')) || at() !== pin.rev) {
    fs.rmSync(folder, {recursive: true, force: true});
    fs.mkdirSync(folder, {recursive: true});
    execFileSync('git', ['init', '-q', folder]);
    // (the reader alone: the tests and the corpus of Leanify are not needed)
    git('sparse-checkout', 'set', '--no-cone', '/reader/', '/package.json', '/LICENSE');
    git('fetch', '-q', '--depth', '1', pin.url, pin.rev);
    git('checkout', '-q', '--detach', 'FETCH_HEAD');
    if (at() !== pin.rev) throw new Error(`The reader of Leanify was not fetched at ${pin.rev}`);
    log(`Fetched Leanify's reader at ${pin.rev.slice(0, 7)}`);
  }
  return path.join(folder, 'reader');
}

/** The folder of the reader, or null if it is not fetched (`npm run reader`). */
export function readerFolder() {
  const folder = process.env.LEANIFY_READER || path.join(here, '.leanify-reader', 'reader');
  return fs.existsSync(path.join(folder, 'pages.mjs')) ? folder : null;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) fetchReader();
