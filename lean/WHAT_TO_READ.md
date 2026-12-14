# The free-period converse no-pumping theorem

[Theorem 2.1](https://doi.org/10.5281/zenodo.25169471) asks which directions in output space are visible when a finite-state Markov process switches periodically among settings. The [sole comparison](RegistryChallenge.lean) proves the free-period result and its short-word bound. The [solution](RegistrySolution.lean) uses Mathlib directly.

## Statement and interpretation

There are n ≥ 1 states and m ≥ 0 output coordinates. At each setting u the real linear operator Qᵤ has zero column sums and exp(t Qᵤ) has strictly positive entries for every t > 0. The formal statement uses positivity of these kernels directly. The paper starts at n = 2. A reference setting o is chosen. The setting type need not be finite or have a topology.

A **hold** keeps one setting for a positive time. A **word** specifies a finite sequence of holds. In the code the list head acts last. On a hold of duration b with incoming state x, the outgoing state is exp(b Qᵤ)x. The integrated output is the integral of Cᵤ exp(t Qᵤ)x from 0 to b. The period mean is the sum of those integrals divided by the sum of the durations. Every nonempty word has exactly one starting probability that returns to itself.

The comparison constructs a stationary reference probability p and a linear potential H. Put c = Cₒp and let mass(x) denote the sum of the coordinates. The normalization and reference equation are

```text
H p = 0
H(Qₒx) = Cₒx − mass(x)c.
```

Let V be the least subspace containing p and invariant under every Qᵤ. Write r = dim V. The theorem identifies three equal real vector spaces.

1. The span of all period means minus c.
2. The same span using only words of at most r+1 holds.
3. The span of Cᵤx − mass(x)c − H(Qᵤx) over all settings u and all x in V.

The mass factor matters because V contains arbitrary linear combinations of states. A single reference hold started at p realizes c. Hence adding c to either direction space gives the corresponding affine hull. Equality of these hulls characterizes all affine constraints. It does not imply that a short word attains every individual mean.

## Proof route

**Periodic probability.** The flow derivative gives mass conservation. For each nonempty word the period operator P has strictly positive entries and column sums one. Subtract the minimum entry of its first row from every entry of that row. The remaining matrix agrees with P on zero-mass vectors and has nonnegative entries and common column sum strictly below one. This gives a strict contraction in the sum of absolute values. A minimizer of the displacement on the compact probability simplex must be fixed, since otherwise its image has smaller displacement. The same argument works inside V. Uniqueness follows by applying contraction to the difference of two fixed probabilities.

**Poisson potential.** The unit-time reference fixed probability p is fixed for all positive times by commutation and uniqueness. Differentiating at zero gives Qₒp = 0. The map x ↦ Qₒx + mass(x)p is injective. A kernel vector has zero mass and is fixed by the reference flow, hence vanishes. Composing its inverse with x ↦ Cₒx − mass(x)c gives H.

**First inclusion.** Generator invariance passes to the exponential series. Periodic trajectories stay in V. Integrating H(Qᵤx) produces the difference of H at the two endpoints of the hold. The differences telescope around the word, leaving the integral of the residual, which lies in its finite-dimensional span.

**Converse and hold count.** For k ≥ 0 span all states reached from p in at most k holds. This increasing sequence starts in dimension one and lies in V. As soon as consecutive spaces agree, taking right derivatives of one further hold proves invariance under every generator. Thus prefixes of length at most r−1 already span V.

Close any prefix of at most r holds by a final reference hold with duration tending to infinity through the positive integers. Its residual is identically zero. Contraction forces the periodic starting probability to tend to p. Continuity then puts the entire prefix integral started at p into the short-word direction space. Differentiate with respect to the last positive hold at zero. This places each residual on every prefix of at most r−1 holds in the same closed space. Linearity proves the reverse inclusion.

## Scope of the library

The [claim map](CLAIM_MAP.tsv) uses the [version 1.02 source](https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis/tree/v1.02). The separate scalar-potential reformulation, fixed-period analytic continuation, general measurable protocols, convex synthesis, replica hierarchy and catalytic applications are outside the comparison. The [26 supporting declarations](DynamicCatalysis/Paper/Statements.lean) include 18 mathematical results with their displayed hypotheses, four abstract consistency witnesses and four deductions from [input structures](DynamicCatalysis/Defs/Inputs.lean). The witnesses only show that the structures can be inhabited.

| Supporting deduction | Examples of supplied inputs |
|---|---|
| Theorems 2.1 and 2.3 | Two implications for annihilating linear functionals, long-block approximants and a fixed point property. The compared theorem proves the free-period span equalities independently. |
| Theorem 3.2 | Realizability under a transformed norm bound, a circulation bound on all realizable matrices and the radius characterization. The analytic hold-count obstruction is separate. |
| Theorem 4.2 | Compactness of the limiting region, inclusion, nesting and a block error estimate |
| Theorems 5.1–6.1 and work bounds | An averaged Bellman bound, two-stroke asymptotics, nonnegative entropy production and work balance |

## How the checks work

See [How to verify](README.md) and the [27 probes](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The independent challenge has one deliberate placeholder and is excluded from proof replay. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time and the checkers installed, `bash scripts/kernel_replay.sh` performs native module replay and checks the declaration export. The inventory reads the public, server and private parts of split modules. The compiler-generated recursion helper for `fourHoldStates` lies outside the safe declaration export and within the native replay scope.

Seven Lean 4.35.0 export checks passed. They used `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche --verified`, `con-ron --verified`, bundled NanoDa and standalone NanoDa 0.4.32. The two NanoDa runs used the same configuration and each reported zero type-checking errors with a separate diagnostic while printing axioms. The script uses bundled NanoDa. For the seventh run, pass the generated `export.ndjson.nanoda.json` file to the separate 0.4.32 binary.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
