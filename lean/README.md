<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-18-000030](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000030&version=2).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_converse-no-pumping-dynamic-catalysis/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: The Converse No-Pumping Theorem, Replica-LP Boundaries, and All-Waveform Limits for Dynamic Catalysis

This folder proves the numbered results of the paper: Theorems 2.1 to 2.3, 3.1, 3.2, 4.2, 4.3, 5.1, 5.2 and 6.1 and Proposition 4.1. It also proves the duality (4.3), the uniform contraction of Section 4.2, and the work identity and the frontier of Section 6.2.

- **About trajectories.** The averages are taken over periodic trajectories of finite words, and in Sections 3, 5 and 6 also over solutions with measurable controls. Fast mixtures are stationary states for averaged rates.
- **No hypothesis from the literature.** Brouwer's no-retraction theorem, which gives the exact realization in Theorem 2.3, and the duality of the replica program are proved here.
- **Not covered:** the tables and other certified computations, the bound for a finite grid of settings in Section 4.1, work for measurable energies, some remarks, and parts of Appendix A. See [WHAT_TO_READ.md](WHAT_TO_READ.md).

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the 42 compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
