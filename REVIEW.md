# Adversarial review

This is a self-review. It records the failure cases considered, the reasoning that addresses them and the limits on the claim.

## Does the result answer the published question?

I compared the [proceedings text](https://proceedings.neurips.cc/paper_files/paper/2024/file/17bae482066287ce54814514cf12f248-Paper-Conference.pdf) with the claim, including Definition 1, Definition 3, Problem 1, Theorem 1 and the second discussion point on p. 10. The rule selects a column-stochastic matrix before seeing the type. The benchmark maximizes the raw Frobenius product subject to the same envy constraints at the true means. No factor of $1/m$ enters the regret. Bounding regret by $mbT$ alone would be vacuous here. The second branch has the required $T^{2/3}$ rate up to logarithms.

The [follow-up on normalized values](https://arxiv.org/abs/2501.07022) has a different main upper bound for proportionality. Its envy-freeness lower bound is consistent with the time exponent here. Title and keyword searches for a polynomial player bound found no prior resolution. A search cannot certify priority. The sprint exclusion list and available target files had no matching question.

## Can the construction break at ties?

1. **No strict feasibility.** Identical or proportional valuation rows can rule out simultaneous strict preference. The capped feasible set only requires weak inequalities and contains the benchmark. The proof never divides by a slack or bundle distance. A zero-weight cycle is permitted.
2. **Losing feasibility under averaging.** Capping only player $i$'s own new utility would fail under a row permutation. The domain caps every bundle for every evaluator against a fixed benchmark. A reordering preserves each cap, and averaging preserves the caps and the column sums. The minimizer need not itself be fair.
3. **Wrong sign or factor of two.** Under the ordered-pair convention, the crossed triangle inequality loses $2D_{i,\pi(i)}$ on the diagonal. Dividing by two leaves the full displacement. After multiplying optimality by two, the cycle weight with coefficient $2r$ is nonpositive. Reducing that coefficient to $r$ can only lower the weight. The term $g_{ii}-g_{ij}$ is the gain from moving to $j$.
4. **Repeated vertices on a maximizing path.** Prepending an edge may repeat a vertex. The part removed is a simple cycle and has weight at most zero. The remaining path has distinct tails and weight at most $\sum_i(g_{ii}+rm)$. This bound depends only on the number of vertices and the total loss, irrespective of how many paths there are. Lean's `split_route` exhibits the permutation closing the discarded prefix.
5. **The corrections themselves enlarge the distance.** An argument that applies an entrywise perturbation bound to the repaired bundles using their old distance would be invalid. The proof first normalizes *each possible* valuation row. Then $q_i\cdot\mathbf 1=1$, and the correction contributes exactly $s_j-s_i$ to the scaled comparison. Only the original bundle difference needs a distance bound. Dividing all columns by the same $1+S>0$ keeps the signs and restores feasibility.
6. **Normalization changes welfare.** True row sums can vary. Each loss $g_{ii}$ is nonnegative, hence $\sum_i R_i g_{ii}\le mbG$ with no cancellation. Rescaling costs at most $S W_u(A)\le mbS$. The LP optimizes the unnormalized estimated welfare.

## Can the learner exploit information it does not have?

- The robust comparator depends on the unknown instance. It is used only in the performance proof. The learning rule uses the clipped means, the box, and the known bounds. `Envy.decision` chooses an optimizer before quantifying over true matrices and benchmarks. `Envy.commitment` applies to any maximizing tie resolution.
- The lower bound $a>0$ makes row normalization legitimate. Two elements of the clipped box can differ by $2\varepsilon$ in an entry. The factor $1+b/a$ also accounts for variation in the row sum. Both terms appear in the coefficient. The auxiliary LP variables for coordinate minima are free to be negative.
- With an independently sampled uniform exploration schedule, conditioning on the counts and assignments does not select for high values. No independence of the counts across pairs is used. If one cell has no observations, the rule is still defined. Such a cell falls under the count failure bound whenever commitment takes place.
- A single confidence event controls all future rounds. Only the recipient's value is observed. Realized integral envy and realized welfare fluctuations lie outside the guarantee.

## Can the horizon or constants hide exponential dependence?

The pure exploration branch has $T\le F+1$. Otherwise $F<T$ implies $T>H$ and $N\ge F\ge H$. This ensures the count bound before an empirical mean is used. The two failure terms sum to at most $3/(4T)$. The ceiling adds at most $mb$ to regret. For fixed $a,b,\sigma$ the coefficient $C$ is quadratic in $n$, $H$ grows at most as $n^5m$ times logarithms, and the cube root gives the stated power $5/3$. No threshold involves an unknown separation of preferences.

For unknown sub-Gaussian scale, the choice $d=\sqrt{\log(4nmT)}$ is guaranteed when $\log(4nmT)\ge\sigma^2$. This follows the sufficiently-large-$T$ convention of the source's Appendix D, equation (14). The unrestricted finite-horizon statement uses a supplied common scale bound. No claim covers a vanishing lower mean bound at unchanged constants.

## Evidence and limits

- [Lean audit](lean/build.log) covers the general deterministic theorem. The real-valued schedule identities, rounding inequalities and confidence premise in `Envy.two_phase` are discharged in the paper. The stochastic process, measurability and concentration arguments have not been formalized.
- [Exact replay](verify.log) checks all 31,287 vector/permutation pairs of lengths 1 through 5 over $\{0,1,3\}$. It also checks 30 LP optima on ten scenarios using rational feasible primal and dual vectors with equal objectives. The robust tests use corner enumeration independently of the compact LP formulation. The 96 schedule tests compare integer cubes and rational quantities. These finite checks cannot establish the universal bound by themselves.
- The paper makes no optimality claim for the exponent of $n$, no uniform positive slack claim for unequal bundles, and no claim to improve the time exponent. The stronger Property 2 of the source is unnecessary for the question in §6.
