# Lane 62 · Locked 15 December 2026

Ariel D. Procaccia, Benjamin Schiffer and Shirley Zhang, [*Honor Among Bandits: No-Regret Learning for Online Fair Division*](https://proceedings.neurips.cc/paper_files/paper/2024/hash/17bae482066287ce54814514cf12f248-Abstract-Conference.html), Advances in Neural Information Processing Systems **37** (NeurIPS 2024), main conference, [DOI 10.52202/079017-0420](https://doi.org/10.52202/079017-0420). [Published PDF, §6 “Discussion”, page 10](https://proceedings.neurips.cc/paper_files/paper/2024/file/17bae482066287ce54814514cf12f248-Paper-Conference.pdf#page=10), second discussion point, verbatim question clause from the final sentence. PDF SHA-256 `dd15ffe580f288852893cc3c888ca975d79c5324771282e39ef454f834cff33b`.

> Whether there exists a bound on the regret that is polynomial in n for learning under envy-freeness in expectation constraints

The rest of the sentence labels the question open. Its complete sentence has SHA-256 `02743509697adc9873f4cda038e3acfa3563fa9aa8d026a2ed5f2864176d95f6` after joining whitespace with single spaces, encoded in UTF-8 through the final period. [The source check](verification/source.py) extracts and verifies that sentence directly from the proceedings PDF.

The preceding text identifies the exponential prefactor in Theorem 1. The target here retains the $\widetilde O(T^{2/3})$ time dependence and the joint $1-1/T$ guarantee of Problem 1, using Definition 1 and the unscaled regret of Definition 3 for unknown means in $[a,b]$, $a>0$.

The [follow-up by Schiffer and Zhang](https://arxiv.org/abs/2501.07022) studies normalized values, improving proportionality and giving a lower bound for envy-freeness. I found no resolution of the polynomial dependence question in searches for the paper title and for envy-freeness, polynomial dependence and bandit regret. I checked the sprint exclusion list and the available sibling target files. No match was present.
