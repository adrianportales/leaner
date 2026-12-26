class Score {
  #points = 0;

  get points() {
    return this.#points;
  }
  set points(amount) {
    this.#points = amount;
  }
}

class TeamScore extends Score {
  get #total() {
    return super.points;
  }
  set #total(amount) {
    super.points = amount;
  }
  #bonus(amount) {
    return super.points += amount;
  }
  play(points) {
    this.#total += points;
    return this.#bonus(1);
  }
}

const score = new TeamScore();
console.log(score.play(3));
console.log(score.play(2));
console.log(score.points);
