# The Converse No-Pumping Theorem, Replica-LP Boundaries, and All-Waveform Limits for Dynamic Catalysis

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/MCPSF.PXZNE  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25451936  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25169471  
**Hexagon Math:** https://hexagonmath.org/2612.01839

## Abstract

We resolve four open problems for periodically driven Markov networks and dynamic catalysis. First, we prove an exact necessary-and-sufficient converse to the stochastic No-Pumping Theorem: for any irreducible generator family and linear currents, the affine hull of period-averaged outputs equals an explicit affine subspace at free and fixed period, reducing under detailed balance at full reachable rank to conductance-ratio constancy on simple cycles, while for bounded outputs the closed attainable region is compact and convex and finite words realize every relative interior point of it. Second, on complete graphs, one scalar control yields zero static, fast, or two-level current yet spans the cycle space via three-level cycles and, at periods of the order of the number of states, explicitly synthesizes a sharp-order circulation ball in optimal quadratic hold count. Third, for continuous data on compact control sets, a nested replica LP hierarchy dual to Bernstein storage functions encloses the attainable region at a sharp inverse-square-root Hausdorff rate. Fourth, a Bellman value function proves an all-waveform catalytic cap, asymptotically matched by a two-stroke square wave, establishing unbounded separation over fast switching, linear in the desorption contrast for bidirectional cycles including uphill pumping.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis/tree/main/lean (Theorems 2.1–2.3, 3.1, 3.2, 4.2, 4.3, 5.1, 5.2, and 6.1, Proposition 4.1, and equations (4.3), (6.2), and (6.3), stated as 42 theorems and checked with lake comparator using nanoda 0.4.32). They are proved under their stated hypotheses using only Lean's three standard axioms, and no result from the literature is assumed. The rates in Theorem 5.2 are formalized, but not their description by scaling slopes, affinity, and detailed balance. Also not formalized are the tables, the brackets for rho(b), and the other certified computations outside the theorems, the remark on computing V and W after Theorem 2.1, the bound for a grid U_0 contained in U in Section 4, the work for measurable G(u) and in the two-hold family in Section 6, and in Appendix A the periodic witness, and the stability of the fast mixture with its limit from short periods. For Theorem 3.2(2) Lean states that the words exist. Their construction is in the proof. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000030&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_converse-no-pumping-dynamic-catalysis/

## Contents

- `paper/converse_no_pumping_dynamic_catalysis_v4.pdf`: the paper (v4, 22 pages).
- `paper/converse_no_pumping_dynamic_catalysis_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- The replay package of the computer-assisted certificates, `current_certificates_v020.tar.gz`, is at tag [`v3`](https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis/tree/v3), and on Zenodo with version 1 (https://doi.org/10.5281/zenodo.25169472).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:18:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
