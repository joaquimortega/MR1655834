# Vendored files

These 17 Lean files are copied from the plane subset of the companion project

> B. Berndtsson and J. Ortega-Cerdà, *On interpolation and sampling in Hilbert spaces of
> analytic functions*, J. Reine Angew. Math. **464** (1995), 109–128 — formalization at
> `github.com/joaquimortega/MR1340337`, commit `9710d41` (same author, Apache-2.0).

They are kept in their original namespace `BOC` and provide:
- Wirtinger calculus, polar coordinates, Pompeiu formula, Cauchy transform, Weyl's lemma, and
  local holomorphic approximation (`Calculus/*`, `Complex/*`);
- uniform separation utilities (`Geometry/Separated`);
- Hilbert-space duality and Hörmander's weighted `L²` estimate for `∂̄` (`Dbar/Duality`,
  `Dbar/Hormander`);
- radial potentials, density transfer, and Theorems 1(a)–(b) and 2(a)–(b) of Berndtsson–
  Ortega-Cerdà (1995) (`Potential/*`, `Plane/*`).

## Compatibility updates for Lean / Mathlib `v4.36.0`

No mathematical statement changed; only the following mechanical/elaboration updates were made so
the vendored library builds warning-free on Lean `v4.36.0` / Mathlib `v4.36.0`:
- `Calculus/Wirtinger.lean`: `contrapose! hz` → `contrapose hz` (2 lines).
- `Calculus/Polar.lean`: direct periodic-interval proof of `lintegral_Ioc_periodic` (avoiding
  `VAddInvariantMeasure` `isDefEq` timeout); `Measure.smul_apply` → `smul_apply`.
- `Complex/Pompeiu.lean`, `Dbar/Duality.lean`: `enorm_*` → `eNorm_*` renames.
- `Geometry/Separated.lean`, `Plane/Sampling.lean`, `Plane/InterpolationAux.lean`,
  `Plane/Averaged.lean`: `ENNReal.summable` → `CompleteLattice.summable`, `ENNReal.tsum_*` /
  `ENNReal.le_tsum` → `tsum_*` / `le_tsum`.
- `Potential/Radial.lean`: explicit binder type `(t : ℝ) (ht : t ∈ Icc (η ^ 2) b)` on line 416.
- `Dbar/Hormander.lean`: split `apriori_identity'` helper lemmas (`bk_A1_reg`, `bk_A2_reg`,
  `bk_hpt`, `bk_integrable_terms`, `integral_eq_add_of_zero_div`) to avoid `whnf` timeout.

## Port to Lean `v4.37.0-rc2` (25 December 2026)

The 17 files are now those of the same commit line of `github.com/joaquimortega/MR1340337` (commit `2d0a020`, after the quality
pass of that project) with the changes needed for Lean `v4.37.0-rc2` / Mathlib `a7bad5a`. No statement and no definition of the
17 files changed. The changes of the quality pass are copyright headers, docstrings, shorter lines, unused names, and helper
lemmas split from long proofs (`Complex/LocalApprox.lean`, `Complex/Pompeiu.lean`). The changes of the port are
`LinearEquiv.coe_coe` → `LinearEquiv.coe_toLinearMap` and `memLp_iff` → `memLp_iff_eLpNorm_of_ne_zero` in `Dbar/Duality.lean`.
