# The Converse No-Pumping Theorem, Replica-LP Boundaries, and All-Waveform Limits for Dynamic Catalysis

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Copyright & Rights:** © 2026 Dave Goel. All rights reserved.

## Summary

This repository accompanies the manuscript *The Converse No-Pumping Theorem, Replica-LP Boundaries, and All-Waveform Limits for Dynamic Catalysis* (`v1.02`, December 13, 2026). It contains:

- `paper_S017_v1.02_f143f0ff.pdf` — Frozen manuscript PDF (22 pages, 636,873 bytes, SHA-256 `0cda8b8fc264870b2a8390072de533c12d5be32ce5e7370cf0b122e4826441d6`, MD5 `f143f0ff567513186753fe9504f8a048`)
- `paper_S017_v1.02.tex` — Self-contained LaTeX source matching the frozen PDF identically
- `current_certificates_v020.tar.gz` — Self-contained computer-assisted verification archive (590,806 bytes, SHA-256 `54a6005056cc227cded69e1cd28e90f9daa2adf17b8100b086fb64286c7eac00`, MD5 `f28bb37e4c4ecede3643617bd4c24c35`)
- `SHA256SUMS.txt` — Cryptographic checksums for all top-level artifacts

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
2. `synthesize.py --verify` — 256-bit Arb Krawczyk contractions on `word3.json`–`word5.json` for $K_3, K_4, K_5$ (§3.2).
3. `replica.py --verify` — Exact-integer verification of all 30 $N$-replica LP dual bounds across $N \in \{2,4,8,16,32\}$ (up to 58,905 histogram states and 294,525 inequalities, §4.4).
4. `certify.py` — 256/384-bit Arb two-hold dynamic-catalysis separation ratios and Bellman bounds along $R = 10\sqrt{K}$ (§5.3).
5. `supplement.py` — 512-bit Arb certifications of the Foley–Razdan (2024) microkinetic model (clipped SI, uncapped, and nonnegative-barrier 1 kHz controls, §6.1).
6. `limit.py` — 180-bit Arb exhaustive 2D rectangle-subdivision global brackets for $\rho(0.01)$, $\rho(1)$, and $\rho(2)$ (§5.3).
7. `replay.py` — 384-bit Arb replay of all 27 saved finite-word objectives and 63 feasible $(J, W)$ work-frontier operating points from `search.json` (§4.4, §5.3, §6.2).
8. `co_bounds.py` — Exact polynomial root-counting static cap ($J_{\mathrm{static}} < 3/25$) and rational fast-switching witness ($J_{\mathrm{fast}} > 0.3183636$) for the nonlinear CO-oxidation negative control (§6.3, Appendix A).
9. `nonlinear.py --verify` — 200-bit Arb order-28 Taylor-ball competitive trapping-rectangle proof for the nonlinear CO-oxidation periodic witness (`co_box.json`, §6.3, Appendix A).

## Durable Preprint Links

- **Zenodo (all versions, durable Concept DOI):** [https://doi.org/10.5281/zenodo.25169471](https://doi.org/10.5281/zenodo.25169471) (v1.02 record `25169472`; hosts frozen PDF and `current_certificates_v020.tar.gz`)
- **Hexagon (durable unversioned URL):** [https://hexagonmath.org/2612.01839](https://hexagonmath.org/2612.01839) (`hexagon:2612.01839`)
- **GitHub repository:** [https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis](https://github.com/david44hello/paper_converse-no-pumping-dynamic-catalysis)
