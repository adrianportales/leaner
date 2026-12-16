let previous = false;
export function negate(value: boolean): boolean {
  previous = value;
  return !previous;
}
