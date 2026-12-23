const price = 7;
let total = 0;

function add(count) {
  const subtotal = price * count;
  total = total + subtotal;
}

{
  let price = 3;
  add(2);
  console.log(price);
}
console.log(total);
