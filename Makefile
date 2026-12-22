.PHONY: build test test262 runtime proof

build:
	lake build

test: test262 runtime proof

test262: build
	node --test test/test262/raw.mjs
	lake build Lemma.Source.Local
	node --test --test-concurrency=1 test/test262*.test.mjs

runtime: build
	lake env lean test/runtime/Parse.lean
	lake env lean test/runtime/Eval.lean
	node --test test/runtime/cli.mjs

proof: build
	lake env lean test/runtime/Proofs.lean
	node --test test/runtime/proof.mjs
