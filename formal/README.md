# Lean coverage

[Transfer.lean](Transfer.lean) contains 13 finite lemmas. **The main percolation theorem has not been formalized.** No definition of the infinite-volume random-cluster law or theorem equating its critical point to a slab threshold appears here.

## Reproduce

Use the pinned Lean 4.37.0 toolchain with Lake. The dependency manifest pins mathlib v4.37.0. From this directory run

```sh
lake exe cache get
lake build Transfer
lake env lean Transfer.lean
```

[verified.txt](verified.txt) records the original axiom output. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. For the optional export check, use `./replay.sh` with the checkers bundled in the pinned toolchain. See [kernel-replay.txt](kernel-replay.txt) for the original run. Its 16,221 declarations count the imported dependencies of the 13 selected results.

## Scope of the lemmas

| Names | Mathematical role |
|---|---|
| `reward` | A two-factor inequality for the reward after merging two clusters. |
| `expMean`, `entropyMoment`, `columnTransfer` | Jensen's inequality, a normalized entropy bound and a finite change of measure assuming the necessary exponential moment. |
| `averagePairs`, `exceptionalPairs` | Second-moment averaging and a bound on the discrepancy of two events. |
| `simplex`, `centredSimplex`, `samePhase` | Selecting a large coordinate and checking that nearby means with separated labels agree. |
| `pressureGap` | An algebraic implication from two pressure-slope bounds and a finite comparison. |
| `mergeRounds` | Iteration assuming a bound at each round. |
| `negativeTilt`, `twoScale` | A perturbed exponential-moment bound and transfer between two finite spaces with explicit errors. |

In particular `Slab.twoScale` assumes a lower bound on a tilted mean (`hm`), domination of one exponential moment by another (`hdom`) and an entropy bound (`he`). Establishing these inputs for the actual model is part of the paper's argument. Likewise the geometric construction of the merge step is still missing from Lean.

[Pick an open task](../CONTRIBUTING.md)
