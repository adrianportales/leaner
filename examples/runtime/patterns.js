function total({price, quantities: [first, ...rest], fee = 1}) {
  let result = first;
  result += rest[0];
  result *= price;
  result += fee;
  return result;
}
console.log(total({price: 3, quantities: [2, 4]}));
