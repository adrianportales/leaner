import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

export function readImageId(file) {
  const image = readFileSync(file, 'utf8').trim();
  assert.match(image, /^sha256:[a-f0-9]{64}$/, 'expected a single image digest in image.id');
  return image;
}
