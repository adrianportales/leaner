// Loaded only by the strict runner. These are individual Node worker peaks,
// excluding their child processes. They cannot be added to obtain peak tree RSS.
import { writeFileSync } from 'node:fs';
import { basename, join } from 'node:path';

if (process.argv[1]?.endsWith('.test.mjs')) {
  process.on('exit', () => {
    const file = join(process.env.LEANER_MEMORY_DIR, basename(process.argv[1]));
    writeFileSync(file, String(process.resourceUsage().maxRSS));
  });
}
