export function difference(x: number): number {
  return (x + 2) - x;
}

export function selfEqual(x: number): boolean {
  return x === x;
}

export function reciprocal(x: number): number {
  return 1 / x;
}

export function sameZero(x: number): boolean {
  return Object.is(x, -0);
}
