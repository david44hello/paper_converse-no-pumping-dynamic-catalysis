# What to read

This guide explains what the Lean files prove about *The Converse No-Pumping Theorem, Replica-LP Boundaries, and All-Waveform Limits for Dynamic Catalysis* and where to look.

## The short version

1. The 42 compared theorems are in `DynamicCatalysis/Paper/Theorems.lean`, under the numbers of the paper.
2. All their definitions are in `DynamicCatalysis/Defs/Model.lean`, in the order of the sections.
3. `RegistryChallenge.lean` repeats the definitions and the 42 theorems with open proofs in one file, for the comparator.

To trust the result, read the first two files. Lean checks the rest.

## The definitions

- **Chains.** A state is a vector in $\mathbb R^n$, and `IsProb` are the probability vectors. `IsGenerator A` is the column convention of the paper, $p'=Ap$: the entry `A j i` is the rate of the jump $i\to j$, and every column sums to 0. `IsIrreducible` says that a chain of jumps with positive rates leads from every state to every other one.
- **Words.** A `Word` is a list of holds, each with a setting and a positive duration. `finalState` is the state at its end, and `totalOutput` is the integral of $C_{u(t)}p(t)$.
- **Averages.** `attainable Q C` is the set $\mathcal A$ of the averages over one period of all periodic trajectories of finite words. `outputs Q C P` is the same for the words with the property `P`, for example a fixed period. `region Q C` is the closure $\mathcal K$.
- **Section 2.** `IsPoisson` is equation (2.1), `reachable` is the smallest invariant subspace $V$ that contains $\pi_0$, and `residualSpan` is $\mathcal W$ of (2.2). `edgeCurrent` is the matrix of the net currents. `circulations G` is the cycle space, as skew-symmetric matrices without divergence. `IsReversibleOn G` is detailed balance on the graph $G$, with positive rates in both directions of every edge.
- **Section 3.** `destGen q` is the generator in which every jump into $j$ has the rate $q_j$. `logLinear` and `gaussian` are the families (3.1) and (3.4). `currents` are the averages of the currents of words. `synthesisRadius q T` is $r_n(T)$.
- **Section 4.** `grid n N` are the histograms of $N$ replicas, as counts, and `frequency N k` is $k/N$. `replicaGen` is the generator (4.1). `outerRegion Q C N` is $\mathcal K_N$: all integrals $\int C_ux\,d\mu(x,u)$ for probability measures $\mu$ on histograms and settings that satisfy the balance equations (4.2). `bernstein N φ` is the polynomial with the Bernstein coefficients $\varphi$.
- **Section 5.** `allowedRates K` are the nonnegative rates with $f,e\le1$ and $d\ge Ke$. `IsSolution` is a solution of (5.1) in integral form, with coverages in the simplex. That the rates are measurable and bounded is a hypothesis of each theorem. `meanTurnover` is the average of $ey-bv$. `stationaryTurnovers a b S` are the turnovers of all stationary states for the rates in $S$. Fast mixtures are the case where $S$ is the closed convex hull of the rates in question. `cycleRate` is the function in (5.2), and `rho b` is its supremum over $t,s>0$.
- **Section 6.** `foleyRates` are the rates (6.1), and `clippedRates` have $d$ clipped at $10^{25}$. `workOutput` is the pair $(J,W)$ with $W=-G\cdot Qp$, and `jumpSum` is the sum $\sum p\cdot\Delta G$ over the switches of a word.

## The theorems

| Paper | Lean, in `Paper/Theorems.lean` | Proof, in the folder `Proofs` |
| --- | --- | --- |
| Setup of Section 2 | `periodic_state`, `reference_state` | `Core/Words`, `Core/Flow`, `Sec2/Converse` |
| Theorem 2.1 | `theorem_2_1`, `theorem_2_1_scalar` | `Sec2/Converse` |
| Theorem 2.2 | `theorem_2_2`, `theorem_2_2_cycles` | `Sec2/DetailedBalance` |
| Theorem 2.3 | `theorem_2_3` | `Sec2/Synthesis`, `Core/Prefix`, `Core/Brouwer`, `Core/Covering` |
| Theorem 3.1 | `theorem_3_1_fast`, `theorem_3_1_two_levels`, `theorem_3_1_area_law`, `theorem_3_1_span` | `Sec3/Basic`, `Sec3/Span` |
| Theorem 3.2 | `theorem_3_2_construction`, `theorem_3_2_radius`, `theorem_3_2_order`, `theorem_3_2_holds` | `Sec3/Relaxed`, `Sec3/Palindrome`, `Sec3/Radius`, `Sec3/Holds` |
| Proposition 4.1 | `proposition_4_1`, `proposition_4_1_programs` | `Sec4/Bernstein`, `Sec4/Programs` |
| Equation (4.3) | `replica_duality` | `Sec4/Slice`, `Sec4/Duality` |
| Section 4.2 | `uniform_contraction` | `Sec4/Contraction` |
| Theorem 4.2 | `theorem_4_2`, `theorem_4_2_intersection` | `Sec4/Slice`, `Sec4/Nesting`, `Sec4/Value`, `Sec4/Storage`, `Sec4/Hausdorff` |
| Theorem 4.3 | `theorem_4_3_triangle`, `theorem_4_3_channels` | `Sec4/Outer`, `Sec4/Triangle`, `Sec4/Channels`, `Sec4/Binomial` |
| Equations (5.1), (5.2) | `turnover_averages`, `rho_attained` | `Sec5/Averages`, `Sec5/Rho` |
| Theorem 5.1 | `theorem_5_1_fast`, `theorem_5_1_short_periods`, `theorem_5_1_all_waveforms`, `theorem_5_1_long_run` | `Sec5/Static`, `Sec5/ShortPeriods`, `Sec5/Strokes`, `Sec5/Bellman`, `Sec5/AllWaveforms` |
| Theorem 5.2 | `theorem_5_2_rates`, `theorem_5_2_two_stroke`, `theorem_5_2_mixture`, `theorem_5_2_separation` | `Sec5/CycleChain`, `Sec5/TwoStroke`, `Sec5/Separation` |
| Theorem 6.1 | `theorem_6_1_rates`, `theorem_6_1_fast_static`, `theorem_6_1_convex`, `theorem_6_1_clipped`, `theorem_6_1_cap`, `theorem_6_1_maximizer`, `theorem_6_1_benchmark` | `Sec6/Rates`, `Sec6/Numbers`, `Sec6/Cap` |
| Section 6.2 | `work_identity`, `work_frontier` | `Sec6/Work`, `Sec6/Frontier` |

## How some proofs go

1. **Theorem 2.3.** Mixtures of attainable points are attained by long words up to an error $O(1/T)$. A continuous map that moves no point of a ball by more than half the radius takes the centre as a value, and this gives the exact point. It follows from Brouwer's no-retraction theorem, which is proved in `Core/Brouwer`.
2. **Theorem 3.2.** A block of four holds can be changed so that its final state stays the same and its current changes by a prescribed small amount. The unperturbed word is followed by its reversal, so its own currents cancel. The bound for the number of holds compares Hausdorff dimensions.
3. **Equation (4.3) and compactness.** A point $y$ lies in $\mathcal K_N$ exactly if $(y,0)$ lies in the convex hull of the points $(C_ux,(L_u\delta_z(x))_z)$, a compact set in finite dimension. A separating functional gives $\varphi$. The minimum is attained, because a function with $L_u\varphi\le0$ everywhere is constant for an irreducible chain.
4. **Nesting.** One replica is removed at random. This commutes with the generators, because the two sides have the same Bernstein polynomial.
5. **Theorem 4.2.** Let $H$ be the maximum of a linear functional $\ell$ on $\mathcal K$, and let $V(p)$ be the supremum over all words of the output $\ell$ from $p$ minus $H$ times the duration. $V$ is finite, Lipschitz by the uniform contraction, and convex, because the output is linear in $p$. Its envelope $\varphi(x)=\min_z\,V(z)+|x-z|^2/(2\varepsilon)$ satisfies the inequality of the replica dual with the level $H+O(\varepsilon)+R/(\varepsilon N)$. The best $\varepsilon$ gives (4.5).
6. **Theorem 5.1 (2).** For fixed durations of both strokes the gain of the idealized cycle is affine in the state, and the value function is the supremum of these gains. This gives a bound for the turnover plus the derivative of a function along every solution.
7. **Section 6.2.** On every hold $W-J\ln b$ is the entropy production plus the derivative of $\sum p_i\ln p_i$. The frontier follows by separation from a quadrant.

## Where the Lean proof differs from the paper

- **Theorem 4.2.** The paper follows the path of the replica chain and estimates its noise. Lean uses the storage function of point 5. The constant is the same.
- **Theorem 2.3.** The paper cites Brouwer's fixed point theorem. Lean proves the no-retraction theorem and uses it instead.

## Where the statements differ from version 3 of the paper

- **Theorem 4.2.** Every $Q_u$ is irreducible. Section 4.1 of the paper does not repeat this.
- **Theorem 5.1 (1).** The cap (5.3) is attained if $K\ge1+b$. For $K\le1+b$ Lean gives the exact greatest turnover $1/(3+b+(1+b)K)$.
- **Theorem 5.1 (2), long-run averages.** Coverages are in the simplex, and the long-run average is a limit superior.
- **Theorem 6.1 (1).** The energy varies over a closed interval.
- **Theorem 6.1 (3).** The value $d^*=a\alpha/(2-\alpha)$ is clamped to the range of $d$ on the interval, and the estimate of the clipped part is for the benchmark of part (2).
- **Theorem 3.1.** The results are stated for the log-linear family (3.1) and also for the normalized family (3.4) of Theorem 3.2.

Footnote 2 in version 3 of the paper describes the first release of the Lean files, with one compared theorem. This release replaces it.

## What is only in the library

- Section 6.2: for a fixed price the outer region exceeds the region by at most the norm of the functional times (4.5). `outer_le_of_region` in `Proofs/Sec4/Hausdorff.lean` says this for every linear functional.
- Appendix A: every stationary state with a constant control has a turnover below $3/25$ (`oxidation_static_cap`), and the fast mixture has a stationary state with a turnover above $0.3183636$ (`oxidation_fast_mixture`), both in `Proofs/Sec6/Oxidation.lean`.

## What is not covered

- The remark after Theorem 2.1 on how to compute the two subspaces.
- Section 4.1: the bound that a finite grid of settings gives for a continuous set of settings.
- The certified computations: the example with six vertices in Section 2.2, the reflected words of Section 3.2 for three to five states, the bounds of Section 4.4, the brackets for $\rho(b)$ and the table of Section 5.3, and the table of Section 6.1.
- Theorem 5.2: the words on the slope ratio, on the affinity $\ln(1/b)$ and on detailed balance at $b=1$. They describe the rates.
- Section 6.2: work for measurable energies, the formula for two holds, and the 63 sampled points.
- Appendix A: the periodic witness of part (2), and in part (3) the stability of the mixture and its limit from short periods.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
