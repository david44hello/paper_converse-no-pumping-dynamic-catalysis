# The Converse No-Pumping Theorem, Replica-LP Boundaries, and All-Waveform Limits for Dynamic Catalysis

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25169471](https://doi.org/10.5281/zenodo.25169471)).

Switch the rates of a small chemical network periodically, and ask what the average current can be. The paper answers this in four steps: which averages are possible at all, how one control can produce every small circulation, how linear programs enclose the set of possible averages, and how much a catalyst can gain from slow switching.

**The theorems are about actual periodic trajectories.** The generators of a finite Markov chain are switched along a finite word of holds, the trajectory comes back to its start, and the output is averaged over the period. For catalysis the rates may be any bounded measurable functions of time. Fast mixtures are stationary states for averaged rates.

**Nothing is taken from the literature as a hypothesis.** All theorems are proved from the definitions, with Lean's three standard axioms. This includes Brouwer's no-retraction theorem, from which the exact realization in Theorem 2.3 follows, the duality of the replica program and the bound for all waveforms.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and 42 theorems. It imports Mathlib only. The library in `lean/DynamicCatalysis/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

**Setting.** $`Q_u`$ are generators of irreducible Markov chains on $`n\ge1`$ states, one for each setting $`u`$, and $`C_u`$ are linear outputs with values in a finite-dimensional space. Every nonempty word of holds has exactly one periodic probability state (`periodic_state`). The reference setting has one stationary state $`\pi_0`$, and the Poisson equation has one solution $`H`$ (`reference_state`). $`\mathcal A`$ is the set of the period averages, and $`\mathcal K`$ is its closure.

**Section 2, which averages are possible.**

- The affine hull of $`\mathcal A`$ is $`c_0+\mathcal W`$, with an explicit subspace $`\mathcal W`$. This holds for free period, for every fixed period, and already for words with at most $`r+1`$ holds, where $`r`$ is the dimension of the reachable space (`theorem_2_1`). A scalar output has the same average over every word if and only if it has a potential on the reachable space (`theorem_2_1_scalar`).
- For detailed balance on a connected graph $`\mathcal W`$ is the intersection of the cycle space with the sum of the spaces $`C_uV`$, where $`V`$ is the reachable space and $`C_u`$ gives the currents (`theorem_2_2`). If the reachable space is everything, then $`\mathcal W=0`$ if and only if the ratios of the conductances are constant on every simple cycle, and equivalently on every 2-connected block (`theorem_2_2_cycles`).
- For outputs with a common bound $`\mathcal K`$ is compact and convex, and one finite word realizes any given point of its relative interior (`theorem_2_3`).

**Section 3, one scalar control on the complete graph.**

- For the log-linear family (3.1) and the normalized family (3.4), static settings and fast mixtures carry no current (`theorem_3_1_fast`), and every measurable control with two values has mean current zero (`theorem_3_1_two_levels`). For the same families three holds give the area law (`theorem_3_1_area_law`), and for $`n\ge3`$ the currents of such words span the cycle space (`theorem_3_1_span`).
- Take $`n\ge3`$ normalized destination columns at distance at most $`1/8`$ from the identity, for example the $`n`$ integer levels of the family (3.4). For any given period every circulation below an explicit bound is the mean current of a word with at most $`16n(2n-1)`$ holds at these settings (`theorem_3_2_construction`). For the integer levels the largest radius $`r_n(T)`$ has the stated bounds (`theorem_3_2_radius`) and for $`T\ge n`$ the order $`1/n`$ (`theorem_3_2_order`). At a fixed period a ball around any circulation needs at least $`D+1`$ holds at the $`n`$ integer levels of (3.4), and at least $`\lceil(D+1)/2\rceil`$ if all its real levels are allowed, $`D=(n-1)(n-2)/2`$ (`theorem_3_2_holds`).

**Section 4, programs for $`N`$ replicas.**

- The generator of $`N\ge1`$ replicas acts on Bernstein polynomials as stated (`proposition_4_1`), and the replica dual certifies the same levels as storage polynomials of degree at most $`N`$ (`proposition_4_1_programs`). From here on the settings form a nonempty compact metric space, and the irreducible generators and the outputs are continuous. In the duality (4.3) the maximum and the minimum are attained (`replica_duality`).
- For $`n\ge2`$ all words of a given positive duration contract vectors of sum zero by one factor $`\theta<1`$ (`uniform_contraction`). Let $`\theta`$ be such a factor for the duration $`\tau`$, let $`\|C_uv\|\le M\|v\|_1`$, and let $`R`$ bound the exit rates. The outer regions $`\mathcal K_N`$ are compact, convex and nested, they contain $`\mathcal K`$, and their Hausdorff distance to it is at most
  $`M(1+2R\tau)\sqrt{2nR\tau}\,/\,((1-\theta)\sqrt N)`$ (`theorem_4_2`). Their intersection is $`\mathcal K`$ (`theorem_4_2_intersection`).
- The order $`1/\sqrt N`$ is sharp, for a triangle with $`\mathcal K=\{0\}`$ (`theorem_4_3_triangle`) and for two channels whose region spans the line (`theorem_4_3_channels`).

**Section 5, the catalytic cycle.** The adsorption rate is 1, the nonnegative rates obey $`f,e\le1`$ and $`d\ge Ke`$ with $`K>0`$, the product returns with the rate $`b\ge0`$, and the coverages lie in the simplex.

- The maximum $`\rho(b)`$ of (5.2) is attained (`rho_attained`), and the three forms of the mean turnover agree (`turnover_averages`).
- Fast mixtures obey the cap (5.3), which is attained if $`K\ge1+b`$ (`theorem_5_1_fast`), and so do short periods in the limit, for rates below a common bound (`theorem_5_1_short_periods`). Every periodic solution with bounded measurable rates has a mean turnover of at most $`\rho(b)+C(b)/K`$ (`theorem_5_1_all_waveforms`), and so have long-run averages (`theorem_5_1_long_run`).
- For the rates (5.12) with $`K\ge1`$, $`R=K`$ and $`q\in[1,K]`$, which are positive and allowed (`theorem_5_2_rates`), a wave with two strokes attains $`\rho(b)`$ up to $`O(1/K)`$ (`theorem_5_2_two_stroke`), and a mixture attains the fast cap asymptotically (`theorem_5_2_mixture`). The ratio of the wave to the supremum of all fast mixtures of this family is asymptotic to $`2\rho(0)\sqrt K`$ for $`b=0`$ and to $`b\rho(b)K`$ for $`b>0`$ (`theorem_5_2_separation`).

**Section 6, published kinetics and work.**

- The rates of Foley and Razdan have the stated power form (`theorem_6_1_rates`). Let $`a>b>0`$ and $`0<\alpha<1`$. For energies in a closed interval no fast mixture is better than the best static setting (`theorem_6_1_fast_static`), and the reciprocal static flux is strictly convex. At the pressures and the exponent of the benchmark, without the clip, the static flux over all real energies has its maximum within 0.00001 eV of 1.04419 eV (`theorem_6_1_convex`). In the clipped benchmark the static setting at the endpoint is the best fast mixture (`theorem_6_1_clipped`).
- For $`a>0`$, $`b\ge0`$ and every measurable control with energies in a closed interval the mean turnover of a periodic solution is at most $`U`$, the maximum of $`af/(a+d+f)`$ on the interval (`theorem_6_1_cap`). The place of the maximum for $`0<\alpha<1`$ (`theorem_6_1_maximizer`) and $`423.254<U<423.255`$ for the clipped benchmark (`theorem_6_1_benchmark`) are proved.
- Let $`b>0`$, and let the rates be positive and continuous on a nonempty compact metric space of settings. If $`fe=dg`$, the mean work of a nonempty word along its periodic probability state is its jump sum divided by the period, and $`W-J\ln b\ge0`$ on the closed region (`work_identity`). The greatest turnover within a work budget that some pair meets has the dual formula (6.3) (`work_frontier`).

**Not covered:** the tables and all other certified computations (Sections 2.2, 3.2, 4.4, 5.3 and 6.1), the remarks on the rates in Theorem 5.2, work for measurable energies, the formula for two holds in Section 6.2, the bound for a finite grid of settings in Section 4.1, the remark after Theorem 2.1 on computing the two subspaces, and of Appendix A the periodic witness and the stability of the fast mixture. The static cap and the value of the mixture in Appendix A are proved in the library, but not compared.

The guide in the folder [`lean`](lean/README.md) explains the definitions and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
