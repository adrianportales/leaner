// Usage after `lake build`: node test/audit-proofs.mjs [--json]
import { auditProofs } from './proofs/audit.mjs';

const report = auditProofs();
if (process.argv.includes('--json')) {
  console.log(JSON.stringify(report));
} else if (report.status === 'passed') {
  console.log(`Replayed ${report.roots.length} Lean theorems at generated-definition scope.`);
} else {
  console.error(`Proof audit ${report.status}.\n${report.errors.join('\n')}`);
}
if (report.status !== 'passed') process.exitCode = 1;
