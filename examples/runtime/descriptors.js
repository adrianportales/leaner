class Meter {
  add(amount) {
    this.count += amount;
    return this.count;
  }
}

const meter = new Meter();
Object.defineProperty(meter, "count", { value: 2, writable: true });
const add = meter.add;
Object.preventExtensions(meter);
console.log(add.call(meter, 3));
console.log(Object.isExtensible(meter));
Object.freeze(meter);
console.log(Object.getOwnPropertyDescriptor(meter, "count").writable);
console.log(Object.isFrozen(meter));
