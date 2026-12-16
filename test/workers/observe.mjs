import { isDeepStrictEqual } from 'node:util';

// Compare only records constructed by trusted observers.
export function compare(expected, actual) {
  return isDeepStrictEqual(expected, actual) ? 'pass' : 'mismatch';
}

// Explicit synchronous events for synthetic controls. Never walk a JS object.
export function trace(run) {
  const events = [];
  const refs = new Map();
  function tag(value) {
    if (typeof value === 'number') {
      const bytes = Buffer.alloc(8);
      bytes.writeDoubleBE(value);
      return { number: Number.isNaN(value) ? 'NaN' : bytes.toString('hex') };
    }
    if (Object(value) === value) {
      if (!refs.has(value)) refs.set(value, refs.size);
      return { ref: refs.get(value) };
    }
    return value;
  }
  const record = (kind, ...values) => events.push([kind, ...values.map(tag)]);
  try {
    run(record);
  } catch (error) {
    record('throw', error);
  }
  return events;
}
