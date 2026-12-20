// Derived from nodejs/node at 48726ac59b20fe3a64eb68e9e15134a65f10e120, lib/internal/buffer.js.
// See NOTICE.txt. Regenerate with extract.mjs.
export function readUInt48LE(first: number, b1: number, b2: number, b3: number, b4: number, last: number): number {
  return first +
    b1 * 256 +
    b2 * 65536 +
    b3 * 16777216 +
    (b4 + last * 256) * 4294967296;
}

export function readUInt40LE(first: number, b1: number, b2: number, b3: number, last: number): number {
  return first +
    b1 * 256 +
    b2 * 65536 +
    b3 * 16777216 +
    last * 4294967296;
}

export function readUInt32LE(first: number, b1: number, b2: number, last: number): number {
  return first +
    b1 * 256 +
    b2 * 65536 +
    last * 16777216;
}

export function readUInt24LE(first: number, b1: number, last: number): number {
  return first + b1 * 256 + last * 65536;
}

export function readUInt16LE(first: number, last: number): number {
  return first + last * 256;
}

export function readUInt8(val: number): number {
  return val;
}

export function readUInt48BE(first: number, b1: number, b2: number, b3: number, b4: number, last: number): number {
  return (first * 256 + b1) * 4294967296 +
    b2 * 16777216 +
    b3 * 65536 +
    b4 * 256 +
    last;
}

export function readUInt40BE(first: number, b1: number, b2: number, b3: number, last: number): number {
  return first * 4294967296 +
    b1 * 16777216 +
    b2 * 65536 +
    b3 * 256 +
    last;
}

export function readUInt32BE(first: number, b1: number, b2: number, last: number): number {
  return first * 16777216 +
    b1 * 65536 +
    b2 * 256 +
    last;
}

export function readUInt24BE(first: number, b1: number, last: number): number {
  return first * 65536 + b1 * 256 + last;
}

export function readUInt16BE(first: number, last: number): number {
  return first * 256 + last;
}

export function readInt48LE(first: number, b1: number, b2: number, b3: number, b4: number, last: number): number {
  const val = b4 + last * 256;
  return (val | (val & 32768) * 0x1fffe) * 4294967296 +
    first +
    b1 * 256 +
    b2 * 65536 +
    b3 * 16777216;
}

export function readInt40LE(first: number, b1: number, b2: number, b3: number, last: number): number {
  return (last | (last & 128) * 0x1fffffe) * 4294967296 +
    first +
    b1 * 256 +
    b2 * 65536 +
    b3 * 16777216;
}

export function readInt32LE(first: number, b1: number, b2: number, last: number): number {
  return first +
    b1 * 256 +
    b2 * 65536 +
    (last << 24); // Overflow
}

export function readInt24LE(first: number, b1: number, last: number): number {
  const val = first + b1 * 256 + last * 65536;
  return val | (val & 8388608) * 0x1fe;
}

export function readInt16LE(first: number, last: number): number {
  const val = first + last * 256;
  return val | (val & 32768) * 0x1fffe;
}

export function readInt8(val: number): number {
  return val | (val & 128) * 0x1fffffe;
}

export function readInt48BE(first: number, b1: number, b2: number, b3: number, b4: number, last: number): number {
  const val = b1 + first * 256;
  return (val | (val & 32768) * 0x1fffe) * 4294967296 +
    b2 * 16777216 +
    b3 * 65536 +
    b4 * 256 +
    last;
}

export function readInt40BE(first: number, b1: number, b2: number, b3: number, last: number): number {
  return (first | (first & 128) * 0x1fffffe) * 4294967296 +
    b1 * 16777216 +
    b2 * 65536 +
    b3 * 256 +
    last;
}

export function readInt32BE(first: number, b1: number, b2: number, last: number): number {
  return (first << 24) + // Overflow
    b1 * 65536 +
    b2 * 256 +
    last;
}

export function readInt24BE(first: number, b1: number, last: number): number {
  const val = first * 65536 + b1 * 256 + last;
  return val | (val & 8388608) * 0x1fe;
}

export function readInt16BE(first: number, last: number): number {
  const val = first * 256 + last;
  return val | (val & 32768) * 0x1fffe;
}
