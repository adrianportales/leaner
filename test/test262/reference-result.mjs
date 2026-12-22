// A submission is not evidence that a container ran the script. Attach
// execution metadata only after validating a reply from the pinned worker.
export function outcome(proc, expected) {
  // Docker can also use 126 for an error inside the container. Only the
  // daemon socket diagnostic identifies the observed pre-launch failure.
  const denied = proc.status === 126 && !proc.stdout &&
    /^docker: permission denied while trying to connect to the Docker daemon socket\b/.test(proc.stderr);
  if (['ENOENT', 'EACCES'].includes(proc.error?.code) || proc.status === 125 || denied) {
    return { status: 'skipped', reason: 'docker-unavailable' };
  }
  if (proc.error?.code === 'ETIMEDOUT' || proc.status === 124) {
    return { status: 'exhausted', reason: 'timeout' };
  }
  if (proc.error || proc.status !== 0 || proc.stderr) {
    return { status: 'exhausted', reason: 'worker-failure' };
  }

  const invalid = { status: 'exhausted', reason: 'invalid-report' };
  let record;
  try {
    record = JSON.parse(proc.stdout);
  } catch {
    return invalid;
  }
  if (!record || JSON.stringify(record) + '\n' !== proc.stdout) return invalid;
  const { node, v8, status, executedSha256 } = record;
  if (executedSha256 !== expected || typeof node !== 'string' || !/^v22\.\d+\.\d+$/.test(node) ||
      typeof v8 !== 'string' || !v8 || Object.keys(record).length !== 4) return invalid;
  if (status === 'harness-failure') return { status, node, v8 };
  if (status !== 'pass' && status !== 'reference-failure') return invalid;
  return { status, node, v8, executedSha256 };
}

export function disposition(results) {
  if (results.length && results.every(r => r.status === 'pass')) return { status: 'passed' };
  if (results.some(r => r.reason === 'docker-unavailable') &&
      results.every(r => r.status === 'pass' || r.status === 'skipped')) {
    return { status: 'blocked', reason: 'docker-unavailable' };
  }
  return { status: 'failed' };
}
