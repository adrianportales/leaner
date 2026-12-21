import Leaner.Source.Heap

-- ECMAScript module SHA-256: c03c5c2d78b182c014239450c315a1129464d94a73d27437a0d8c92240535b5e
namespace Transfer

private def ts_function0 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .module, arity := 0, selfName := none, body := #[
    .lit .undefined,
    .reserve "totalAfterTransfer" true,
    .init "totalAfterTransfer",
    .lit .undefined,
    .reserve "selfTransfer" true,
    .init "selfTransfer",
    .lit .undefined,
    .reserve "failedTransfer" true,
    .init "failedTransfer",
    .lit .undefined,
    .reserve "checkedTransfer" true,
    .init "checkedTransfer",
    .reserve "Account" true,
    .closure 1,
    .write "checkedTransfer",
    .closure 2,
    .write "failedTransfer",
    .closure 3,
    .write "selfTransfer",
    .closure 4,
    .write "totalAfterTransfer",
    .enter,
    .reserve "Account" false,
    .privateName "#balance",
    .classStart 5 false,
    .read "#balance",
    .lit .undefined,
    .classField false,
    .lit (.string [116, 114, 97, 110, 115, 102, 101, 114, 84, 111]),
    .closure 6,
    .classMethod .method false,
    .lit (.string [99, 104, 101, 99, 107, 101, 100, 84, 114, 97, 110, 115, 102, 101, 114, 84, 111]),
    .closure 7,
    .classMethod .method false,
    .lit (.string [98, 97, 108, 97, 110, 99, 101]),
    .closure 8,
    .classMethod .method false,
    .dup 0,
    .init "Account",
    .classFinish,
    .leave,
    .init "Account",
    .moduleEnd] }

private def ts_function1 : _root_.Leaner.Source.Heap.Function :=
  { name := "checkedTransfer", form := .ordinary, arity := 2, selfName := none, source := some (0, 983, 156), body := #[
    .reserve "start" true,
    .reserve "amount" true,
    .param 0,
    .init "start",
    .param 1,
    .init "amount",
    .reserve "account" false,
    .read "Account",
    .read "start",
    .construct 1,
    .init "account",
    .read "account",
    .dup 0,
    .lit (.string [99, 104, 101, 99, 107, 101, 100, 84, 114, 97, 110, 115, 102, 101, 114, 84, 111]),
    .get,
    .swap,
    .object,
    .read "amount",
    .call 2,
    .pop,
    .read "account",
    .dup 0,
    .lit (.string [98, 97, 108, 97, 110, 99, 101]),
    .get,
    .swap,
    .call 0,
    .ret,
    .lit .undefined,
    .ret] }

private def ts_function2 : _root_.Leaner.Source.Heap.Function :=
  { name := "failedTransfer", form := .ordinary, arity := 2, selfName := none, source := some (0, 788, 186), body := #[
    .reserve "start" true,
    .reserve "amount" true,
    .param 0,
    .init "start",
    .param 1,
    .init "amount",
    .reserve "account" false,
    .read "Account",
    .read "start",
    .construct 1,
    .init "account",
    .catchAt 25,
    .enter,
    .read "account",
    .dup 0,
    .lit (.string [116, 114, 97, 110, 115, 102, 101, 114, 84, 111]),
    .get,
    .swap,
    .object,
    .read "amount",
    .call 2,
    .pop,
    .leave,
    .leave,
    .jump 37,
    .enter,
    .pop,
    .enter,
    .read "account",
    .dup 0,
    .lit (.string [98, 97, 108, 97, 110, 99, 101]),
    .get,
    .swap,
    .call 0,
    .ret,
    .leave,
    .leave,
    .lit .undefined,
    .ret] }

private def ts_function3 : _root_.Leaner.Source.Heap.Function :=
  { name := "selfTransfer", form := .ordinary, arity := 2, selfName := none, source := some (0, 628, 151), body := #[
    .reserve "start" true,
    .reserve "amount" true,
    .param 0,
    .init "start",
    .param 1,
    .init "amount",
    .reserve "account" false,
    .read "Account",
    .read "start",
    .construct 1,
    .init "account",
    .read "account",
    .dup 0,
    .lit (.string [116, 114, 97, 110, 115, 102, 101, 114, 84, 111]),
    .get,
    .swap,
    .read "account",
    .read "amount",
    .call 2,
    .pop,
    .read "account",
    .dup 0,
    .lit (.string [98, 97, 108, 97, 110, 99, 101]),
    .get,
    .swap,
    .call 0,
    .ret,
    .lit .undefined,
    .ret] }

private def ts_function4 : _root_.Leaner.Source.Heap.Function :=
  { name := "totalAfterTransfer", form := .ordinary, arity := 3, selfName := none, source := some (0, 421, 198), body := #[
    .reserve "left" true,
    .reserve "right" true,
    .reserve "amount" true,
    .param 0,
    .init "left",
    .param 1,
    .init "right",
    .param 2,
    .init "amount",
    .reserve "from" false,
    .reserve "to" false,
    .read "Account",
    .read "left",
    .construct 1,
    .init "from",
    .read "Account",
    .read "right",
    .construct 1,
    .init "to",
    .read "from",
    .dup 0,
    .lit (.string [116, 114, 97, 110, 115, 102, 101, 114, 84, 111]),
    .get,
    .swap,
    .read "to",
    .read "amount",
    .call 2,
    .pop,
    .read "from",
    .dup 0,
    .lit (.string [98, 97, 108, 97, 110, 99, 101]),
    .get,
    .swap,
    .call 0,
    .read "to",
    .dup 0,
    .lit (.string [98, 97, 108, 97, 110, 99, 101]),
    .get,
    .swap,
    .call 0,
    .binary .add,
    .ret,
    .lit .undefined,
    .ret] }

private def ts_function5 : _root_.Leaner.Source.Heap.Function :=
  { name := "Account", form := .baseClass, arity := 1, selfName := none, source := some (0, 0, 412), body := #[
    .reserve "balance" true,
    .param 0,
    .init "balance",
    .read "*this*",
    .read "#balance",
    .read "balance",
    .put,
    .pop,
    .lit .undefined,
    .ret] }

private def ts_function6 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .method, arity := 2, selfName := none, source := some (0, 102, 100), body := #[
    .reserve "other" true,
    .reserve "amount" true,
    .param 0,
    .init "other",
    .param 1,
    .init "amount",
    .read "*this*",
    .read "#balance",
    .getKeep,
    .read "amount",
    .binary .sub,
    .put,
    .pop,
    .read "other",
    .read "#balance",
    .getKeep,
    .read "amount",
    .binary .add,
    .put,
    .pop,
    .lit .undefined,
    .ret] }

private def ts_function7 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .method, arity := 2, selfName := none, source := some (0, 208, 149), body := #[
    .reserve "other" true,
    .reserve "amount" true,
    .param 0,
    .init "other",
    .param 1,
    .init "amount",
    .read "#balance",
    .read "other",
    .inOp,
    .logicalNot,
    .branch .falsy 14,
    .lit (.bool false),
    .ret,
    .jump 14,
    .read "*this*",
    .dup 0,
    .lit (.string [116, 114, 97, 110, 115, 102, 101, 114, 84, 111]),
    .get,
    .swap,
    .read "other",
    .read "amount",
    .call 2,
    .pop,
    .lit (.bool true),
    .ret,
    .lit .undefined,
    .ret] }

private def ts_function8 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .method, arity := 0, selfName := none, source := some (0, 363, 47), body := #[
    .read "*this*",
    .read "#balance",
    .get,
    .ret,
    .lit .undefined,
    .ret] }

def ts_program : _root_.Leaner.Source.Heap.Program :=
  { code := #[ts_function0, ts_function1, ts_function2, ts_function3, ts_function4, ts_function5, ts_function6, ts_function7, ts_function8], exports := [("totalAfterTransfer", "totalAfterTransfer"), ("selfTransfer", "selfTransfer"), ("failedTransfer", "failedTransfer"), ("checkedTransfer", "checkedTransfer")], sources := #["class Account {\n    \x23balance;\n\n    constructor(balance) {\n        this.\x23balance = balance;\n    }\n\n    transferTo(other, amount) {\n        this.\x23balance -= amount;\n        other.\x23balance += amount;\n    }\n\n    checkedTransferTo(other, amount) {\n        if (!(\x23balance in other)) return false;\n        this.transferTo(other, amount);\n        return true;\n    }\n\n    balance() {\n        return this.\x23balance;\n    }\n}\n\nexport function totalAfterTransfer(left, right, amount) {\n    const from = new Account(left);\n    const to = new Account(right);\n    from.transferTo(to, amount);\n    return from.balance() + to.balance();\n}\n\nexport function selfTransfer(start, amount) {\n    const account = new Account(start);\n    account.transferTo(account, amount);\n    return account.balance();\n}\n\nexport function failedTransfer(start, amount) {\n    const account = new Account(start);\n    try {\n        account.transferTo({}, amount);\n    } catch {\n        return account.balance();\n    }\n}\n\nexport function checkedTransfer(start, amount) {\n    const account = new Account(start);\n    account.checkedTransferTo({}, amount);\n    return account.balance();\n}\n"] }

def ts_init : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.instantiate ts_program

def «totalAfterTransfer» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "totalAfterTransfer" args

def «selfTransfer» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "selfTransfer" args

def «failedTransfer» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "failedTransfer" args

def «checkedTransfer» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "checkedTransfer" args

end Transfer
