function choose(x) {
  if (x) {
    return x;
  }
  return "fallback";
}

console.log(choose("hello"));
console.log(choose(0));
