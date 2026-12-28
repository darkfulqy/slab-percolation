# Contributing

Review reports, small Lean proofs and counterexamples are welcome. You can work on any of the items below independently. Please look for an existing [issue](https://github.com/darkfulqy/slab-percolation/issues) before opening a new one.

## First Lean task

Start with [Lemma 2.1](paper/main.tex) and the existing [Slab.reward](formal/Transfer.lean).

For real $q\ge1$, $h\ge0$ and a finite list of nonnegative masses $a_i$, define
$$
g_h(a)=(\exp(ha)+q-1)/q.
$$
Prove
$$
\prod_i g_h(a_i)\le g_h\left(\sum_i a_i\right).
$$

A list induction suffices. Check the empty list, positivity of each denominator and the sign needed when multiplying the induction hypothesis. The binary step should reuse `Slab.reward`. Real masses allow the window weights in Section 7. A follow-up is to compare products along a coarsening of a finite partition. The random-cluster conditioning in Lemma 2.1 remains a separate step.

## Further independent tasks

| Manuscript | Proposed contribution | Boundary to state explicitly |
|---|---|---|
| §2, Lemma 2.1 | Define the joint spin and edge weights on a finite graph and prove the component-colouring identity. | Marked sites may share a cluster. Separate the two colours only on disconnection. |
| §3, Lemma 3.1 | Derive the window comparison from finite relative entropy and a chain rule. | The windows are disjoint. Their conditional laws may be dependent. |
| §6, Lemma 6.1 | Check the conditional law left after exposing a wired cluster. | Distinguish paths inside the box from connectivity via an exterior partition. |
| §7, Lemmas 7.1–7.2 | Justify the moment comparison supplied as `hdom` to `Slab.twoScale`. | Conditional Jensen uses the reference colouring law. The nonlinear tilt can correlate colours. |
| §8, Lemma 8.1 | Derive the one-round reduction assumed in `Slab.mergeRounds`. | Track the original clusters and reserve fresh randomness for each round. |
| §1, Theorems 1.1–1.2 | Propose definitions of finite free slabs and the bulk threshold and state the targets. | Keep the thickness fixed before the infimum over lengths. Separate any assumptions from proved lemmas. |

## Submitting work

1. Give the paper section, theorem number or exact source lines and the commit you used.
2. For paper feedback, include the problematic implication and a proposed fix or test when possible. A precise gap report is useful even without a solution.
3. For Lean changes, use the pinned toolchain, build the project and show the axiom dependencies of new theorems. Keep unproved inputs explicit. Flag changes to the mathematical statement. Avoid `sorry`, `admit`, new axioms and hidden replacements of the main claim.
4. Include only material you are entitled to share. Please omit downloaded papers, compiled dependencies, caches and credentials.

The project welcomes small pull requests. Please identify any AI assistance used for the proposed changes and describe which parts you checked.
