class Account {
    #balance;

    constructor(balance) {
        this.#balance = balance;
    }

    transferTo(other, amount) {
        this.#balance -= amount;
        other.#balance += amount;
    }

    checkedTransferTo(other, amount) {
        if (!(#balance in other)) return false;
        this.transferTo(other, amount);
        return true;
    }

    balance() {
        return this.#balance;
    }
}

export function totalAfterTransfer(left, right, amount) {
    const from = new Account(left);
    const to = new Account(right);
    from.transferTo(to, amount);
    return from.balance() + to.balance();
}

export function selfTransfer(start, amount) {
    const account = new Account(start);
    account.transferTo(account, amount);
    return account.balance();
}

export function failedTransfer(start, amount) {
    const account = new Account(start);
    try {
        account.transferTo({}, amount);
    } catch {
        return account.balance();
    }
}

export function checkedTransfer(start, amount) {
    const account = new Account(start);
    account.checkedTransferTo({}, amount);
    return account.balance();
}
