# Slab percolation at integer cluster weights

[Read the manuscript](paper/main.pdf) · [One-page guide](paper/guide.pdf) · [Formalization roadmap](CONTRIBUTING.md) · [中文说明](docs/zh.md)

**Open for mathematical review and Lean contributions.** This is an AI-generated research draft. The proposed proof has not been independently peer-reviewed. The main theorems have neither a Lean statement nor a Lean proof in this repository.

## The question

Consider nearest-neighbour random-cluster percolation on $\mathbb Z^d$. For $p$ strictly above the bulk critical point, can one keep all but two dimensions at a fixed finite width and still obtain a uniform positive connectivity bound under free boundary conditions?

The draft proposes an affirmative answer for integer $q\ge 2$ and $d\ge 3$. For the box
$$
S(L,N) = [-L,L]^{d-2} \times [-N,N]^2 \cap \mathbb Z^d,
$$
the claim is that some $L$ depending only on $p,q,d$ satisfies
$$
\inf_{N\ge 1}\min_{x\in S(L,N)}
\phi^{\mathrm{free}}_{S(L,N),p,q}(0\leftrightarrow x)>0.
$$

The focus is integer $q\ge 3$. See [Duminil-Copin and Tassion, Questions 5 and 6](https://arxiv.org/abs/1707.07626), [Bodineau on the Ising case](https://arxiv.org/abs/math/0309300), and [Severo on the connection to free surface tension](https://arxiv.org/abs/2312.06831). The draft makes no claim for noninteger cluster weights.

## How to help

- **Review the mathematics.** Check the two-arm estimate in [Section 6](paper/three.tex), the change of measure in [Section 7](paper/transfer.tex), or the uniformity in exterior boundary conditions in [Section 8](paper/glue.tex). A counterexample or a missing hypothesis is a valuable contribution.
- **Formalize a small step.** A good entry point is to extend `Slab.reward` to the merging of a finite list of cluster sizes. The [roadmap](CONTRIBUTING.md) gives a precise target.
- **Check priority.** If you know an overlapping result, please give the theorem number, parameters and boundary conditions in an [issue](https://github.com/darkfulqy/slab-percolation/issues).

## What has been checked

| Artifact | Scope |
|---|---|
| [Transfer.lean](formal/Transfer.lean) | 13 finite statements covering parts of the pressure, entropy, colour selection and counting arguments. [Assumptions and replay instructions](formal/README.md). |
| [Exact checks](checks/README.md) | Small graphs, conditional colour averages and minimal grid cuts. These are finite tests. |
| [Manuscript sources](paper/main.tex) | The paper contains the proposed infinite-volume arguments. Their validity remains open to review. |

The main proof ends in Section 8. Section 9 covers consequences. Sections 10–11 and Appendix A discuss invariant states and can be reviewed separately.

## Reproduce the artifacts

Run the finite tests with Python 3.11 or newer, using the standard library.

```sh
python3 checks/slab_factor.py
python3 checks/quadratic.py
python3 checks/cuts.py
git diff --exit-code -- checks
```

To rebuild the PDFs with Tectonic, run the following from the repository root.

```sh
cd paper
tectonic main.tex
tectonic guide.tex
```

For Lean, see [formal/README.md](formal/README.md).

## License and provenance

The original code and repository documentation are available under the [MIT License](LICENSE). The [manuscript and guide](paper/LICENSE.md) are available under CC BY 4.0. Third-party papers and local processing data are excluded.

The manuscript and initial checks were developed with OpenAI Codex. Neither an institutional affiliation nor endorsement by the cited researchers is claimed. Please cite the commit you reviewed when reporting an issue.
