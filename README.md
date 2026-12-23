# Polynomial Player Dependence for Envy-Free Bandit Allocation

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554447.svg)](https://doi.org/10.5281/zenodo.25554447)

**Yuanhongde Wang** · Independent preprint · December 15, 2026

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Source question](TARGET.md) · [Lean](lean/Envy.lean) · [Exact verification](verification/verify.py) · [Review](REVIEW.md)

The [NeurIPS 2024 question of Procaccia, Schiffer and Zhang](https://proceedings.neurips.cc/paper_files/paper/2024/file/17bae482066287ce54814514cf12f248-Paper-Conference.pdf#page=10) asks whether regret under envy-freeness in expectation can depend polynomially on the number of players. **Yes.** With $n$ players, $m$ item types and $T$ rounds, the bound in their welfare units is

$$
\widetilde O_{a,b,\sigma}\!\left(n^{5/3}m^{4/3}T^{2/3}\right).
$$

With probability at least $1-1/T$, the welfare bound and all per-round envy comparisons hold together. This uses the paper's uniform type distribution, bandit feedback and positive mean bounds $0<a\le u_{ik}\le b$. With a known sub-Gaussian bound the result holds for every horizon. Without that input, the paper gives an explicit sufficiently-large-horizon guarantee, following the convention in the source's Appendix D.

## Why the coefficient is polynomial

Start with an envy-free allocation. Cap each player's value for every new bundle by that player's original utility. Within these caps minimize the sum of normalized utility losses plus a penalty on all pairwise bundle distances. Averaging with a row permutation reduces the penalty by at least the total distance moved. This controls the weight of every cycle of possible envy comparisons. Maximum simple path weights then give small, nonnegative shares that can be added to every column before rescaling.

The resulting allocation is a comparison point for the robust linear program. The learning rule uses only observations and the given bounds. Section 4 gives a two-player example where the robust optimum loses exactly half the estimation radius in welfare.

## Reproduce

Run the following commands from the repository root. The exact checks use Python 3.10 or newer and the standard library.

```sh
python3 verification/verify.py
```

The [verification log](verify.log) records the rational LP checks, midpoint enumeration and schedule checks. To check the source separately, install PyMuPDF and run `python3 verification/source.py FILE.pdf` on the [original proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2024/file/17bae482066287ce54814514cf12f248-Paper-Conference.pdf).

For Lean 4.33.1, use Elan, Lake and Linux `flock`. The first command retrieves the pinned dependencies and the Mathlib cache for the imports. The second builds the project, checks the file with warnings as errors and validates all nine axiom reports.

```sh
(cd lean && ./locked.sh lake exe cache get $(awk '/^import/{print $2}' Envy.lean))
./lean/audit.sh
```

[Build log](lean/build.log) · [Mathlib pin](lean/lake-manifest.json)

| Result | Declaration |
| --- | --- |
| Crossed triangle inequality and permutation bound | `Envy.midpoint` |
| Simple paths, caps and transfers | `Envy.potentials`, `Envy.transfers` |
| Robust comparison for arbitrary finite sets | `Envy.robust` |
| LP existence and choice before the true instance is known | `Envy.optimizer`, `Envy.decision` |
| Joint deterministic bound for exploration and commitment | `Envy.two_phase` |

The Lean theorem takes the schedule identities and the simultaneous confidence event as hypotheses. The paper proves concentration, the probability guarantee, and the connection between the chosen schedule and these identities. The exact checks cover finite instances.

To rebuild the manuscript with pdfLaTeX, run

```sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

## Attribution

This is an AI-assisted independent preprint addressing a question in a NeurIPS paper. [Citation metadata](CITATION.cff) and [license terms](LICENSE) accompany the manuscript and software. The software uses MIT and the manuscript uses CC BY 4.0.
