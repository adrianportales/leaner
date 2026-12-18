import { projectCompiler, captureProject } from './emit.mjs';
import { encodeResponse, maxRequest } from './protocol.mjs';

async function main() {
  const [, , action, packageDir] = process.argv;
  if (process.argv.length !== 4 || !['tools', 'check'].includes(action)) throw new Error('Invalid worker arguments');
  const compiler = projectCompiler(packageDir);
  if (action === 'tools') return JSON.stringify(compiler.tools);
  let size = 0;
  const parts = [];
  for await (const part of process.stdin) {
    size += part.length;
    if (size > maxRequest) throw new Error('ProjectCheck size limit');
    parts.push(part);
  }
  const capture = captureProject(compiler, Buffer.concat(parts).toString('latin1'));
  return encodeResponse(capture);
}

try {
  process.stdout.write(await main());
} catch (error) {
  process.stderr.write(String(error.message).replace(/[\r\n]/g, ' ').slice(0, 1024));
  process.exitCode = 1;
}
