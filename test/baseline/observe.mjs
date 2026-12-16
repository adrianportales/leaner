import { createHash } from 'node:crypto';
import { appendFileSync, readFileSync } from 'node:fs';
import { basename, isAbsolute, join } from 'node:path';

export const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
export const digestFile = path => sha256(readFileSync(path));

// The test runner isolates suites in separate processes. Keep each stream in
// invocation order, independent of how concurrently the suites finish.
export function observe(args, input, { status, stdout, stderr }) {
  const dir = process.env.LEANER_BASELINE_DIR;
  if (!dir) return;
  const suite = basename(process.argv[1]);
  // Clap includes the platform executable suffix in the help banner only.
  if (args[0] === '--help') stdout = stdout.replace('Usage: leaner.exe ', 'Usage: leaner ');
  const record = {
    args: args.map(arg => isAbsolute(arg) ? '<scratch>/' + basename(arg) : arg),
    stdin: sha256(input), status, stdout: sha256(stdout),
  };
  if (status !== 0) {
    // CLI tests cover both text and JSON. Omit environment-specific messages.
    if (args.includes('--json')) {
      record.diagnostics = JSON.parse(stderr).map(({ code, line, column }) => [code, line, column]);
    } else {
      record.diagnostics = Array.from(stderr.matchAll(/^.*?:(\d+):(\d+): (\w+) /gm),
        ([, line, column, code]) => [code, Number(line), Number(column)]);
    }
    if (!record.diagnostics.length) throw new Error('Missing diagnostic for ' + JSON.stringify(args));
  }
  appendFileSync(join(dir, suite + '.jsonl'), JSON.stringify(record) + '\n');
}
