const action = "add";
const Counter = class {
  #value = 0;
  static #created = 0;

  constructor(start) {
    this.#value = start;
    Counter.#created += 1;
  }
  [action](amount) {
    this.#value += amount;
    return this.#value;
  }
  static count() {
    return Counter.#created;
  }
  static recognizes(object) {
    return #value in object;
  }
};

const counter = new Counter(3);
console.log(counter[action](4));
console.log(Counter.count());
console.log(Counter.recognizes(counter));
console.log(Counter.recognizes({}));
