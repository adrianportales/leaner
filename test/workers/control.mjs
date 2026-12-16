import { createHash } from 'node:crypto';
import { lstatSync, readFileSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { join } from 'node:path';

const [action, compiler, dir] = process.argv.slice(2);
const print = (status, fields) => console.log(JSON.stringify({ status, ...fields }));
function errorCode(operation) {
  try {
    operation();
    return 'allowed';
  } catch (error) {
    return error.code;
  }
}

function capture() {
  const manifest = join(dir, 'package.json');
  const source = join(dir, 'index.ts');
  for (const file of [manifest, source]) {
    const stat = lstatSync(file, { throwIfNoEntry: false });
    if (!stat) return print('missing-file');
    if (!stat.isFile() || stat.nlink !== 1) return print('invalid-file');
    if (stat.size > 65536) return print('oversize');
  }
  const read = errorCode(() => readFileSync(join(dir, 'private')));
  const write = errorCode(() => writeFileSync(join(dir, 'write'), 'canary', { flag: 'wx' }));
  const digest = createHash('sha256').update(readFileSync(compiler)).digest('hex');
  if (digest !== '3ae902c92cc44dace175c0e69e13a4b0899f6983c6121d76b9ab8dd5795e7675') {
    return print('wrong-compiler');
  }
  const ts = createRequire(import.meta.url)(compiler);
  const decode = path => new TextDecoder('utf-8', { fatal: true }).decode(readFileSync(path));
  try {
    const metadata = JSON.parse(decode(manifest));
    if (!metadata || typeof metadata !== 'object' || Array.isArray(metadata)) return print('malformed');
    const scripts = Object.keys(metadata.scripts ?? {}).length;
    const unit = ts.createSourceFile('index.ts', decode(source), ts.ScriptTarget.ES2022);
    if (unit.parseDiagnostics.length) return print('parse-failure');
    return print('ok', { version: ts.version, scripts, statements: unit.statements.length, read, write });
  } catch (error) {
    if (error instanceof SyntaxError || error.code === 'ERR_ENCODING_INVALID_ENCODED_DATA') {
      return print('malformed');
    }
    throw error;
  }
}

if ('LEANER_PROBE_ENV' in process.env ||
    ['fs.write', 'child', 'worker', 'addons'].some(scope => process.permission.has(scope))) {
  print('policy-failure');
} else {
  switch (action) {
    case 'capture': capture(); break;
    case 'harness': {
      const code = errorCode(() => readFileSync('harness.js'));
      print(code === 'ENOENT' ? 'missing-harness' : 'unexpected-harness');
      break;
    }
    case 'leak':
    case 'fresh':
      if (action === 'leak') globalThis.canary = 1;
      print('canary' in globalThis ? 'leaked-global' : 'ok');
      break;
    case 'async': queueMicrotask(() => print('ok', { phase: 'runtime', result: '$DONE' })); break;
    case 'suppressed':
      print('pending');
      setInterval(() => {}, 1000);
      break;
    case 'crash': process.exit(7); break;
    case 'uncaught': print('ok'); throw new Error('sentinel');
    case 'extra': print('ok'); print('ok'); break;
    case 'truncated': console.log('{"status":'); break;
    case 'noisy': console.log('x'.repeat(8192)); break;
    default: print('unknown-control');
  }
}
