// Local W06 controls only. Each pair keeps the input files fixed while changing
// one compiler option. Only main.ts is a root, even in two-file projects.
const strict = 'export function negate(value: boolean): boolean {\n  return !value;\n}\n';
const relative = 'import { limit } from "./dep.js";\nexport const value = limit + 1;\n';
const valid = 'export const limit: number = 7;\n';
const invalid = '/* 🚀 */ export const limit: number = "wrong";\r\n';
const inlined = 'import { Flag } from "./dep.js";\nexport const flags = [Flag.Zero, Flag.Alias];\n';
const flags = 'export const enum Flag { Zero = -0, One = 1, Alias = One }\n';
const typed = 'import { type Box } from "./dep.js";\nexport function read(box: Box) { return box.n; }\n';
const box = 'export interface Box { n: number }\nexport const initialized = true;\n';

function project(name, mode, main, dep) {
  const files = { 'main.ts': main };
  const edges = [];
  if (dep !== undefined) {
    files['dep.ts'] = dep;
    edges.push({ from: 'main.ts', specifier: './dep.js', to: 'dep.ts' });
  }
  return { name, mode, roots: ['main.ts'], files, edges };
}

export const cases = [
  project('strict', 'standard', strict),
  project('relative', 'standard', relative, valid),
  project('enum-erased', 'standard', inlined, flags),
  project('enum-preserved', 'preserve', inlined, flags),
  project('invalid', 'standard', relative, invalid),
  project('denied', 'deny', relative, invalid),
  project('noEmit', 'noEmit', strict),
  project('declarations', 'declarations', strict),
  project('unchecked', 'unchecked', relative, invalid),
  project('bom', 'bom', '\ufeffexport const mark = "🚀";\r\n'),
  project('elided', 'standard', typed, box),
  project('verbatim', 'verbatim', typed, box),
];
