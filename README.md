# Nonogram Solver

[![Bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/h05meigames/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/h05meigames/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A from-scratch nonogram (paint-by-numbers) solver, built for make.fun's
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202)
bounty ($150 in USDC).

## How it works

`main.ts` (Node 22, no dependencies) answers a whole set of 10 puzzles in one
run: it reads `$MAKEFUN_INPUT_DIR/<id>/puzzle.txt` and writes
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` for every instance.

- **Exact line solving:** for each row and column, prefix/suffix dynamic
  programming over the clue enumerates what every placement allows, and cells
  forced in all placements are fixed. Lines are re-solved to a fixed point.
- **Placement probing:** a line with only a few placements is tried
  placement by placement; a placement that contradicts is eliminated, and
  cells every surviving placement agrees on are forced.
- **Probing:** every unknown cell is tried filled and empty; a value that
  contradicts is ruled out, and cells both trials agree on are forced.
- **Deterministic search:** when probing stalls, depth-first search branches
  on the placements of the line with the fewest placements (a whole line at
  once), falling back to single-cell branching on the most constrained line
  when every line has many placements. The search budget is counted in line
  solves, never in wall-clock time, so two runs write byte-identical output.
- **Any valid grid counts:** a puzzle with more than one solution is answered
  with the first one found; a puzzle with no solution is answered with its
  propagated partial grid (unknown cells empty), still in the stated format.

## Try make.fun

Sign up through my referral link: https://make.fun/r/0ene8b3q

## License

MIT — see `LICENSE`.
