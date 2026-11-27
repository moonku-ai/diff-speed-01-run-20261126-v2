# diff-speed v2 — WASM Myers diff

[![make.fun](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/moonku-ai/diff-speed-01-run-20261126-v2/rank.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/moonku-ai/diff-speed-01-run-20261126-v2/reward.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)

Entry for [Diff two texts faster, 27 November 2026](https://make.fun/competitions/diff-speed-01-run-20261126)
on [make.fun](https://make.fun): an exact drop-in for makefun-diff 1.0.0, faster.

## How it works

The whole solver is hand-written WebAssembly (`myers.wat`, 4.4 KB compiled):
tokenize + line interning (FxHash table) + prefix/suffix trim + greedy Myers
with the deletion tie-break + V-based backtrack + makefun-diff patch
formatting, all inside WASM. `solve.js` is only thin glue (UTF-8 in, patch
string out); `main.ts` is the house driver, kept as shipped.

The greedy Myers loop is ~28M (d, k) iterations on the practice set. The same
loop in JavaScript costs ~550 ms; in WASM it costs ~220 ms (median, 4 cases),
~1.8x faster than the v1 JS entry (~400 ms) and ~6x faster than the house
baseline (~1340 ms).

## Correctness

Byte-identical to makefun-diff 1.0.0 on:

- the practice set: 4/4
- 20 cases generated with the kit's own generator: 20/20
- 300 random small cases (mutations incl. block moves): 300/300

No caching between cases: `solve()` resets all per-case state on every call,
so the two graded executions agree byte for byte.

## Layout

- `solve.js` — ES module, `run(input)`; embeds the WASM module (base64)
- `myers.wat` — the hand-written WAT source of the solver
- `main.ts` — the house driver (reads `/input/cases.json`, writes `/output/answers.json`)

## License

MIT — see `LICENSE`.
