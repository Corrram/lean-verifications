// Where the site takes Leanify's reader from (its folder `reader/`: the pages of a
// certified article and their client side).
//
// The certificates are made by the revision of Leanify that `lakefile.toml` pins. The
// reader only reads their reports, so it can be newer than that pin: `leanify-reader.json`
// names its revision, which is fetched into `website/.leanify-reader/`. Without that file
// the reader is the one of the pinned package, `.lake/packages/leanify/reader`.
// `LEANIFY_READER` names a folder to use in their place (a working copy of Leanify).
import fs from 'node:fs';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const pinFile = path.join(here, 'leanify-reader.json');

/** The pin of the reader, `{url, rev}`, or null if the reader is that of the Lean package. */
export const readerPin = () => fs.existsSync(pinFile) ? JSON.parse(fs.readFileSync(pinFile, 'utf8')) : null;

/** Fetch the pinned revision of the reader, unless it is there. Returns its folder. */
export function fetchReader({log = console.log} = {}) {
  const pin = readerPin();
  if (!pin) return null;
  if (!/^https:\/\/github\.com\/[\w.-]+\/[\w.-]+$/.test(pin.url) || !/^[0-9a-f]{40}$/.test(pin.rev)) throw new Error('leanify-reader.json: expected {url, rev} with a GitHub address and a full commit');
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

/** The folder of the reader, or null if there is none (the Lean package is not fetched). */
export function readerFolder(root) {
  const folder = process.env.LEANIFY_READER || (readerPin() ? path.join(here, '.leanify-reader', 'reader') : path.join(root, '.lake/packages/leanify/reader'));
  return fs.existsSync(path.join(folder, 'pages.mjs')) ? folder : null;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) fetchReader();
