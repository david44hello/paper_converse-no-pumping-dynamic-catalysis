# Kernel axiom audit

Lean reported dependencies for 45 distinct declarations in 45 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `NoPumping.outer_le_of_region` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.oxidation_fast_mixture` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.oxidation_static_cap` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.periodic_state` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.proposition_4_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.proposition_4_1_programs` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.reference_state` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.replica_duality` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.rho_attained` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_2_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_2_1_scalar` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_2_2` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_2_2_cycles` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_2_3` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_3_1_area_law` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_3_1_fast` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_3_1_span` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_3_1_two_levels` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_3_2_construction` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_3_2_holds` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_3_2_order` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_3_2_radius` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_4_2` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_4_2_intersection` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_4_3_channels` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_4_3_triangle` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_5_1_all_waveforms` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_5_1_fast` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_5_1_long_run` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_5_1_short_periods` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_5_2_mixture` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_5_2_rates` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_5_2_separation` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_5_2_two_stroke` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_6_1_benchmark` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_6_1_cap` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_6_1_clipped` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_6_1_convex` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_6_1_fast_static` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_6_1_maximizer` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.theorem_6_1_rates` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.turnover_averages` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.uniform_contraction` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.work_frontier` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoPumping.work_identity` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
