export interface Request {
  readonly amount: bigint;
  readonly enabled: boolean;
}

export function grant(available: bigint, requested: bigint): bigint {
  if (available <= 0n || requested <= 0n) return 0n;
  return requested <= available ? requested : available;
}

export function allocate(available: bigint, requests: readonly Request[]): bigint {
  let used = 0n;
  for (const request of requests) {
    if (request.enabled) {
      used += grant(available - used, request.amount);
    }
  }
  return used;
}
