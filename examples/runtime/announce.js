function announce(message) {
  if (!message) {
    console.log("empty");
    return;
  }
  console.log(message);
}

announce("");
if (true) {
  console.log(announce("hello"));
}
