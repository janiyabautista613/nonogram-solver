# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/janiyabautista613/nonogram-solver/rank.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/janiyabautista613/nonogram-solver/reward.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)

Entry for the make.fun bounty **"Build the best nonogram solver, 2 December 2026"**
(`nonogram-solver-01-run-20261202`, $150, 50 places).

## What it is

A single self-contained program, `main.ts` (Node 22, no dependencies), that solves
a set of 10 nonogram puzzles in one run: it reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row). It is fully
deterministic — every budget is a work count, never the wall clock — so two
executions write the same bytes.

## Method

- **Exact line solving** by forward/backward dynamic programming over the clue
  blocks, which also counts the consistent placements of a line.
- **Constraint propagation** to a fixed point, with a trail so a search step can
  be undone without copying the grid.
- **Full probing**: every unknown cell tried both ways; a value that contradicts
  is ruled out, and cells both trials agree on are fixed.
- **Depth-first search branching on whole lines**: the line with the fewest
  consistent placements is tried placement by placement (with probing of the
  branch line's cells first), falling back to single-cell branching when no line
  has a small exact placement count.
- **Work budgets** per puzzle (and a global cap) keep the whole 10-instance run
  well inside the 60-second wall on one CPU.

## Local results (practice set)

| | Score |
|---|---|
| This entry | **600,000** (6 of 10 instances solved) |
| House baseline (line-guess 1.0.0) | 200,000 (2 of 10) |

- i001–i006 solved exactly; i007–i010 (60–70 a side, loose random instances whose
  lines carry hundreds of millions of placements) are answered in format with a
  bounded exact search.
- Whole practice run: ~12 seconds locally, deterministic across runs.

## Run it locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=path/to/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT — see [LICENSE](LICENSE).
