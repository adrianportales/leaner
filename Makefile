.PHONY: build test test262 operations runtime proof

build:
	lake build

test: test262 operations runtime proof

test262: build
	lake build test262-parse test262-harness
	python3 -m unittest discover -s test/test262 -p 'test_*.py'
	python3 test/test262/suite.py

operations: build
	lake build Lemma.Source.Local
	node --test --test-concurrency=1 test/test262*.test.mjs

runtime: build
	lake env lean test/runtime/Parse.lean
	lake env lean test/runtime/Eval.lean
	node --test test/runtime/cli.mjs test/runtime/assignments.mjs

proof: build
	lake env lean test/runtime/Proofs.lean
	node --test test/runtime/proof.mjs
