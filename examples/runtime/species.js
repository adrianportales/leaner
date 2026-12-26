class Values extends Array {
  static get [Symbol.species]() {
    return Array;
  }
}

const values = new Values(2, 3);
Array.prototype.push.call(values, 4);

const scale = function (factor) {
  return function (value) {
    return value * factor;
  };
};
const doubled = values.map(scale(2));

console.log(doubled[2]);
console.log(doubled instanceof Values);
console.log(Object.is(Object.getPrototypeOf(doubled), Array.prototype));
