# Multiscale Martingale Variance Telescoping, Exact Three-Regime Poincaré Propagation, Hierarchical Block-Spin Gauge Benchmarks, and Sharp Metastability Obstructions

**AIRR.SCIENCE Record:** `ARR-2026-6RKVSY9K529RTVRV` (Version 2)  
**Canonical URL:** https://airr.science/papers/ARR-2026-6RKVSY9K529RTVRV/  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Licenses:** Code & Data under MIT (`LICENSE`); Manuscript under CC-BY-4.0 (`LICENSES/MANUSCRIPT.md`).

## Overview

This repository contains the complete, self-contained, formally verified Version 2 reconstruction of `ARR-2026-6RKVSY9K529RTVRV`:

1. **Standalone Zero-Mathlib Lean 4.36.0 Formalization (`lean/`):** 56 audited headline theorems proved from first principles over an axiomatic Archimedean ordered field (`OrdField`, instantiated by `Rat`) across six modules:
   - `lean/OrderedFieldCore.lean` (9 audited theorems: Bernoulli inequality, Archimedean exponential divergence, exact telescoping, geometric sum identity, Young's parameterized square inequality, weighted Cauchy–Schwarz, weak/strict algebraic product dominance `(1 - sum w) * prod (1 + w) < 1`, and exponential-free tail-splitting uniform product bound)
   - `lean/MartingaleVarianceCore.lean` (11 audited theorems: concrete `FinProbSpace`, `CoarseMap`, `FiniteFiltration`, Law of Iterated Expectations, L²-orthogonality, Law of Total Variance, Tower Property, Martingale Difference Orthogonality, exact N-scale variance telescoping, exact fine-scale tail identity, and 4D block-averaging adjoint budgets `8/7` and `4/3`)
   - `lean/MultiscalePoincareTrichotomy.lean` (16 audited theorems: general non-homogeneous propagation, exact three-regime spectral-gap trichotomy, two-stage UV-transient/IR-contraction stability, Young-optimized absorption, and barrier-free triangular martingale closure strictly dominating Version 1 Eq. (18))
   - `lean/HierarchicalGaugeBenchmarks.lean` (9 audited theorems: exact `b`-ary hierarchical block-spin / dual Z₂ plaquette-tree magnetization saturation at the Kesten–Stigum pushforward threshold `theta = b * t^2`, exact rational witnesses across all three regimes, exact two-spin Z₂ decimation, exact 3-plaquette Bianchi-constrained Z₂ gauge cell, and two-scale coupled Gaussian exposing Version 1's cutoff `rho^2 = 1/3`)
   - `lean/SharpMetastabilityObstructions.lean` (11 audited theorems: rare-boundary bimodal metastability blow-up, rare-boundary supercritical `theta_eff = 299/200`, supercritical/critical refutations of single-scale conditional-gap sufficiency, exact 3-state refutation of Version 1 Theorem 3.1, Version 1 Eq. (18) collapse at `W_2 = 9/8 > 1` vs. uniform triangular cap `77/20`, pointwise conditional-variance counterexample, knife-edge phase-transition sharpness at `theta = 1`, and master certification bundle)
   - `lean/AuditAxioms.lean` (verifies all 56 headline declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)

2. **AST-Audited Zero-Float Exact Rational/SymPy Suite (`src/verify_zero_float.py`, `tests/test_multiscale_poincare.py`):**
   - Enforces 0 float literals, 0 `float()` calls, and 0 floating-point imports across `src/` and `tests/`.
   - Cross-checks all 5 exact rational/SymPy suites (6/6 `pytest -W error` tests), including brute-force enumeration of `b`-ary trees up to 256 states and exact symbolic eigenvalues of reversible Markov generators.

3. **Publication-Grade Self-Contained Manuscript (`paper.pdf`, `paper.tex`, `references.bib`, `figures/*.pdf`):**
   - 16-page stamped AIRR.SCIENCE v2 manuscript with 3 deterministic vector figures (`scripts/generate_figures.py`), complete Scope & Formalization Boundary ledger, and zero continuum 4D Yang–Mills or Millennium mass-gap overclaims.

## Quick Verification

```bash
lake build
lake env lean lean/AuditAxioms.lean
python3 src/verify_zero_float.py
pytest -v -W error tests/
```
