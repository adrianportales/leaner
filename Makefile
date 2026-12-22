.PHONY: build test test262 runtime

build:
	lake build

test: test262 runtime

test262: build
	node --test test/test262/raw.mjs
	lake build Lemma.Source.Local
	node --test --test-concurrency=1 test/test262*.test.mjs

runtime: build
	lake env lean test/runtime/Parse.lean
	lake env lean test/runtime/Eval.lean
	node --test test/runtime/cli.mjs
