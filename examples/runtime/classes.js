class Counter {
  static created = 0;
  constructor(start = 0) {
    this.value = start;
    Counter.created += 1;
  }
  add(amount) {
    this.value += amount;
    return this.value;
  }
}

class StepCounter extends Counter {
  constructor(start, step) {
    super(start);
    this.step = step;
  }
  add() {
    return super.add(this.step);
  }
  get doubled() {
    return this.value * 2;
  }
}

const counter = new StepCounter(3, 2);
console.log(counter.add());
console.log(counter.doubled);
console.log(StepCounter.created);
