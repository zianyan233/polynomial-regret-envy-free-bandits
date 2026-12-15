STATUS: SOLVED

The [NeurIPS 2024 question](TARGET.md) has an affirmative answer. For fixed positive mean bounds and fixed noise scale, the regret bound is $\widetilde O(n^{5/3}m^{4/3}T^{2/3})$ in the source's units, jointly with envy-freeness in expectation at every round with probability at least $1-1/T$. With a known sub-Gaussian bound the statement holds for every horizon. The version requiring no such input holds for sufficiently large horizons as specified in [Theorem 1](paper/main.pdf).

- [Proof](paper/main.tex) and [adversarial self-review](REVIEW.md)
- [Lean 4.33.1 and Mathlib](lean/Envy.lean) prove the deterministic theorem for arbitrary finite player and type sets. [Nine axiom reports](lean/build.log) show only standard axioms. The paper supplies the probability argument and the substitution of schedule parameters.
- [Exact verification](verification/verify.py) passed all checks in [verify.log](verify.log).

Independent AI-assisted result, pending external review. The proof addresses the regret question. It does not assert an optimal player exponent.
