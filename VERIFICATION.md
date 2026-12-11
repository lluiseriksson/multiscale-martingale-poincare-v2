# Verification Report — ARR-2026-6RKVSY9K529RTVRV (v2)

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (standalone, zero Mathlib)
- **Compiler Flags:** `-DwarningAsError=true`
- **Audited Headline Declarations:** `56` (all verified in `lean/AuditAxioms.lean`)
- **Axiom Footprint:** strictly within `[propext, Classical.choice, Quot.sound]` (25 declarations depend on zero axioms; 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`)
- **Zero-Float Exact Python/SymPy Suite:** `src/verify_zero_float.py` (AST guard: 2 files checked, 0 float violations; 5/5 suites passed; `data/exact_verification_summary.json` generated)
- **Pytest Suite:** `pytest -v -W error tests/` — 6/6 passed with zero warnings
- **Manuscript:** `paper.pdf` (16 pages, 825,971 bytes, stamped AIRR.SCIENCE v2, `check_pdf_presentation.py` PASSED, 0 legacy-archive references)
- **Canonical PDF SHA-256:** `b87bc50bf4288e86b7f4523bcf31e3f7375313f79dc01bfd1a38fc5b72ee4523`
