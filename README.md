# etna-rocq-stlc

STLC property-based testing workload for
[Etna](https://github.com/alpaylan/etna-cli) (Rocq/Coq).

## Usage

```
etna experiment create my-exp
etna workload add https://github.com/alpaylan/etna-rocq-stlc
```

## Counterexamples and seeds

A `solve` run that finds a bug reports its `counterexample` as one case, in
the format of the `witnesses` in `etna.toml`: the expression,
`(App (Abs TBool (Var 0)) (Bool #t))` (`Src/Serialize.v` prints it). The `test`
capability (`Replay.native <inputs-file> <property>`) reads cases in that
format, and also an expression in a one-element tuple, `(e)`, and a type in
parentheses, `(TBool)`, and runs the property over them.

`--seed N` after the property name seeds QuickChick's random state, so the
same seed reproduces the same trial (the same number of tests and the same
counterexample) for the three generator strategies.

`TypeBasedFuzzer` takes `--seed N` too, but its trials are not reproducible:
the fuzz loop's energy schedule (QuickChick's `Stub.ml`) depends on the CPU
time each test takes, so two runs with the same seed diverge once the loop has
saved interesting inputs. The seed only fixes the random state.
