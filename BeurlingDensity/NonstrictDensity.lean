import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits
import BeurlingDensity.Comparison
import BerndtssonOrtegaCerda.Plane.Averaged

/-!
# M08 — Nonstrict density conditions (Corollary 1, Proposition 4, Corollary 2)

Strip/rectangle construction of uniformly separated test sequences with prescribed uniform density
`1 / c`, bridge to `BOC.theorem2a` and `BOC.theorem2b` via smooth regularization, **Corollary 1**
(p. 258, with the citation/density swaps corrected, NOTEBOOK N-16), **Proposition 4** (pp. 258–259,
with explicit `IsFiniteUnionSeparated Γ`, NOTEBOOK N-17), and **Corollary 2** (p. 259).

See `blueprint/M08_NonstrictDensity.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Strip/rectangle construction (p. 258): for every `c > 0`, there is a uniformly separated set
`Λ ⊆ ℂ` with `D^-_φ(Λ) = D^+_φ(Λ) = 1 / c`. -/
theorem exists_separated_with_density {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c) :
    ∃ Λ : Set ℂ, IsSeparated Λ ∧
      lowerDensity μ Λ = ENNReal.ofReal c⁻¹ ∧ upperDensity μ Λ = ENNReal.ofReal c⁻¹ := sorry

/-- Sufficiency of `D^+_φ(Γ) < 2/π` for interpolation in `𝓕^2_φ` (via `BOC.theorem2a` = [1,
Theorem 2a] on the smooth mollification `2ψ`). -/
theorem isInterpolating_two_of_upperDensity_lt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hd : upperDensity μ Γ < criticalDensity) :
    IsInterpolating φ 2 Γ := sorry

/-- Sufficiency of `D^-_φ(Γ) > 2/π` for sampling in `𝓕^2_φ` (via `BOC.theorem2b` = [1,
Theorem 2b] on the smooth mollification `2ψ`). -/
theorem isSampling_two_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hd : criticalDensity < lowerDensity μ Γ) :
    IsSampling φ 2 Γ := sorry

/-- **Corollary 1, sampling part (p. 258):** If `Γ` is a uniformly separated sampling sequence for
`𝓕^2_φ`, then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary1_sampling {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hS : IsSampling φ 2 Γ) :
    criticalDensity ≤ lowerDensity μ Γ := sorry

/-- **Corollary 1, interpolating part (p. 258):** If `Γ` is an interpolating sequence for `𝓕^2_φ`,
then `D^+_φ(Γ) ≤ 2/π`. -/
theorem corollary1_interp {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hI : IsInterpolating φ 2 Γ) :
    upperDensity μ Γ ≤ criticalDensity := sorry

/-- **Proposition 4 (pp. 258–259, NOTEBOOK N-17):** If `Γ` is a finite union of uniformly separated
sequences and is sampling for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then for every `0 < ε < m`, `Γ` is sampling
for `𝓕^2_{φ - ε|z|²}`. -/
theorem prop4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ) (hS : IsSampling φ p Γ)
    {ε : ℝ} (hε0 : 0 < ε) (hεm : ε < m) :
    IsSampling (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 Γ := sorry

/-- **Corollary 2 (p. 259):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`), then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ) :
    criticalDensity ≤ lowerDensity μ Γ := sorry

end BD
