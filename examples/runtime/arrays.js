const items = [1, 2];
const alias = items;
alias.push(3);

class IndexDescriptor {
  get value() { return items.length + 4; }
  get enumerable() { return true; }
}

Object.defineProperty(items, "4", new IndexDescriptor());
console.log(items.length);
console.log(Object.hasOwn(items, 3));
console.log(alias[4]);
console.log(Array.isArray(items));
