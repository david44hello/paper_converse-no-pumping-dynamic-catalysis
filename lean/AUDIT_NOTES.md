# Notes on scope

## Assumptions

No file declares an axiom, and no theorem has a published theorem as a hypothesis. The hypotheses are the assumptions of the paper about the chain, the outputs and the controls.

| Theorem of the paper | What is given |
| --- | --- |
| Theorem 2.1 | irreducible generators on $n\ge1$ states, any set of settings, linear outputs with values in a finite-dimensional space, a reference setting with its stationary state and its Poisson solution (they exist by `reference_state`) |
| Theorem 2.2 | detailed balance on one connected finite simple graph with positive rates in both directions of every edge. For the criterion the reachable space is $\mathbb R^n$ |
| Theorem 2.3 | in addition to Theorem 2.1 a common bound of the outputs |
| Theorem 3.1 | the family (3.1) or (3.4). Part (3): $n\ge3$ and $n$ distinct levels |
| Theorem 3.2 | $n\ge3$ and $T>0$. For the construction $n$ probability columns with norm distance at most $1/8$ from the identity |
| Proposition 4.1 | a matrix whose columns sum to 0, or generators for the two programs, and $N\ge1$ |
| Equation (4.3), Theorem 4.2 | a nonempty compact metric space of settings, continuous irreducible generators and continuous linear outputs, and $N\ge1$. For (4.5) numbers $M,R,\tau,\theta$ with the stated meaning. They exist by compactness and by `uniform_contraction` |
| Theorem 5.1 | $b\ge0$, $K>0$, bounded measurable rates with $f,e\le1$ and $d\ge Ke$, and solutions with coverages in the simplex |
| Theorem 5.2 | $b\ge0$, and a pair $(t,s)$ that attains $\rho(b)$. It exists by `rho_attained` |
| Theorem 6.1 | $a>b>0$ and $0<\alpha<1$ in part (1), $a>0$ and $b\ge0$ in part (3), energies in a closed interval, and coverages in the simplex |
| Section 6.2 | $b>0$ and positive rates that are continuous on a nonempty compact metric space of settings, with $fe=dg$ for the work identity and the second law |

## Conventions

- **Order of a word.** The first entry of the list is the first hold.
- **Currents.** They are skew-symmetric matrices. The Frobenius norm and the entrywise norm count both orders of a pair, as in the paper.
- **Solutions.** Equation (5.1) is stated in integral form, so the rates need only be measurable and bounded. The coverages are in the simplex by definition.
- **Fast switching** means stationary states for rates in the closed convex hull. `theorem_5_1_short_periods` connects this with actual solutions of short period.
- **Long-run averages.** The averages over $[0,T]$ are bounded, and the statement is about their limit superior as $T\to\infty$.
- **Two families in Section 3.** Theorem 3.1 is stated for both. Theorem 3.2 is about the normalized one.
- **Hypotheses that the proof does not need.** `theorem_3_1_fast` holds for every family of weights, `theorem_6_1_cap` holds without $b\ge0$, and `work_identity` holds without the topology. The statements keep the setting of the paper.
- **Default values.** Lean gives a value to every expression, for example 0 to $1/0$ and to an integral that does not exist. The averages divide by a positive period. The integrals exist: along a hold the outputs are continuous, and the rates in Sections 5 and 6 are measurable and bounded while the coverages are continuous. In the outer regions the settings form a compact space and the data are continuous, or there are finitely many settings. The suprema are real ones: $\rho(b)$ is attained, the radius $r_n(T)$ has the bounds of `theorem_3_2_radius` for every $T>0$, and the supremum $S(K)$ in `theorem_5_2_separation` lies between 0 and the fast cap. The limit superior is one of bounded averages. The Hausdorff distance is between nonempty compact sets. The logarithms have positive arguments.
