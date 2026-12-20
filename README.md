# The Converse No-Pumping Theorem, Replica-LP Boundaries, and All-Waveform Limits for Dynamic Catalysis

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 13, 2026; This version: December 20, 2026; registry link added; mathematics unchanged)

## Abstract

We resolve four open problems for periodically driven Markov networks and dynamic catalysis. First, we prove an exact necessary-and-sufficient converse to the stochastic No-Pumping Theorem: for any irreducible generator family and linear currents, the affine hull of period-averaged outputs equals an explicit affine subspace at free and fixed period, reducing under detailed balance at full reachable rank to conductance-ratio constancy on simple cycles, while finite words realize every relative interior point of the compact convex attainable region. Second, on complete graphs, one scalar control yields zero static, fast, or two-level current yet spans the cycle space via three-level cycles and explicitly synthesizes a sharp-order circulation ball in optimal quadratic hold count. Third, a nested replica LP hierarchy dual to Bernstein storage functions encloses the attainable region at a sharp inverse-square-root Hausdorff rate. Fourth, a Bellman value function proves an all-waveform catalytic cap matched by a two-stroke square wave, establishing unbounded linear separation over fast switching including uphill pumping. The free-period affine-hull equality and supporting steps of the other proofs are verified in Lean.

## Lean 4 Formalization

Only the free-period converse no-pumping affine-hull theorem was checked locally with `lake comparator` using `nanoda 0.4.32` (zero custom axioms) and registered on Palomar at [`PALOMAR-2026-12-18-000030`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000030&version=1). Supporting algebraic and inequality steps of the other proofs are formalized separately in the companion library at tag `v2.01`:  
[https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis/tree/v2.01/lean](https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis/tree/v2.01/lean)

## Files

This repository accompanies the manuscript *The Converse No-Pumping Theorem, Replica-LP Boundaries, and All-Waveform Limits for Dynamic Catalysis* (`v3`, December 20, 2026). It contains:

- `converse_no_pumping_dynamic_catalysis_v3.pdf` — Frozen manuscript PDF (22 pages, 666,074 bytes, SHA-256 `43ba18b14615291d4bb0d86b3e1010ca4479614468019fd52cab86b1d8d04aad`, MD5 `2675cacdb2fc859a3c394158df6709bc`)
- `converse_no_pumping_dynamic_catalysis_v3.tex` — Self-contained LaTeX source matching the frozen PDF identically (110,129 bytes, SHA-256 `93ad414dd726653c66ba5ac0fc8190690dc0450cbc5f4c100bdae88aded8dfc4`, MD5 `9804383d3cbe9a00b32f2de206593459`)
- `current_certificates_v020.tar.gz` — Self-contained computer-assisted verification archive (590,806 bytes, SHA-256 `54a6005056cc227cded69e1cd28e90f9daa2adf17b8100b086fb64286c7eac00`, MD5 `f28bb37e4c4ecede3643617bd4c24c35`)
- `SHA256SUMS.txt` — Cryptographic checksums for all top-level artifacts

The first version (`v1.02`) remains available at tag `v1.02`.

## Independent Verification on CPU

The reference verification run uses Python 3.14.4, `python-flint` 0.9.0 (Arb arbitrary-precision ball arithmetic), and SymPy 1.14.0. No network access, GPU, external dataset, or external optimization solver is required.

```bash
sha256sum -c SHA256SUMS.txt
tar xzf current_certificates_v020.tar.gz
cd current_certificates
python3 -B verify_all.py
```

`verify_all.py` checks the internal 48-file `SHA256SUMS` manifest and executes all nine verification modules from scratch (set `CERTIFICATE_WORKERS=<N>` optionally to parallelize independent cases):

1. `graph.py` — Exact rational Krylov rank checks on the bowtie-and-bridge graph (§2).
2. `synthesize.py --verify` — 256-bit Arb Krawczyk contractions on `word3.json`–`word5.json` for `K₃, K₄, K₅` (§3.2).
3. `replica.py --verify` — Exact-integer verification of all 30 `N`-replica LP dual bounds across `N ∈ {2, 4, 8, 16, 32}` (up to 58,905 histogram states and 294,525 inequalities, §4.4).
4. `certify.py` — 256/384-bit Arb two-hold dynamic-catalysis separation ratios and Bellman bounds along `R = 10√K` (§5.3).
5. `supplement.py` — 512-bit Arb certifications of the Foley–Razdan (2024) microkinetic model (clipped SI, uncapped, and nonnegative-barrier 1 kHz controls, §6.1).
6. `limit.py` — 180-bit Arb exhaustive 2D rectangle-subdivision global brackets for `ρ(0.01)`, `ρ(1)`, and `ρ(2)` (§5.3).
7. `replay.py` — 384-bit Arb replay of all 27 saved finite-word objectives and 63 feasible `(J, W)` work-frontier operating points from `search.json` (§4.4, §5.3, §6.2).
8. `co_bounds.py` — Exact polynomial root-counting static cap (`J_static < 3/25`) and rational fast-switching witness (`J_fast > 0.3183636`) for the nonlinear CO-oxidation negative control (§6.3, Appendix A).
9. `nonlinear.py --verify` — 200-bit Arb order-28 Taylor-ball competitive trapping-rectangle proof for the nonlinear CO-oxidation periodic witness (`co_box.json`, §6.3, Appendix A).

## Durable Preprint Links

- **Zenodo (v3):** [https://doi.org/10.5281/zenodo.25451936](https://doi.org/10.5281/zenodo.25451936) ([latest version, Concept DOI: 10.5281/zenodo.25169471](https://doi.org/10.5281/zenodo.25169471))
- **Hexagon (durable unversioned URL):** [https://hexagonmath.org/2612.01839](https://hexagonmath.org/2612.01839) (`hexagon:2612.01839`)
- **GitHub repository:** [https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis](https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis)

## Rights

© 2026 Dave Goel. All rights reserved for the paper, its LaTeX source, and the verification archive on `main`. The Lean 4 code at tag `v2.01` is licensed under the Apache License 2.0 (see `LICENSE` at that tag).
