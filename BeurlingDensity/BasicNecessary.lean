import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar

/-!
# M04 — Basic necessary conditions for sampling and interpolation (Propositions 1–3)

Formalization of Propositions 1, 2, and 3 (§3, pp. 253–254), together with the non-circular proof
that every interpolating sequence has finite interpolation constant `interpConst φ p Γ < ∞`
(via the Open Mapping Theorem on the graph-norm Banach space, NOTEBOOK N-08).

See `blueprint/M04_BasicNecessary.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- **Proposition 1 (p. 253):** For `1 ≤ p < ∞`, the Plancherel–Pólya upper bound
`‖f|Γ‖_{φ,p} ≲ ‖f‖_{φ,p}` holds for all `f ∈ 𝓕^p_φ` if and only if `Γ` is a finite union of
uniformly separated sequences. -/
theorem prop1 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ) :
    (∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f) ↔
      IsFiniteUnionSeparated Γ := sorry

/-- **Proposition 2 (p. 253):** Every sampling sequence `Γ` for `𝓕^p_φ` (`1 ≤ p ≤ ∞`) contains a
uniformly separated subsequence `Γ' ⊆ Γ` which is also sampling for `𝓕^p_φ`. -/
theorem prop2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hS : IsSampling φ p Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ IsSampling φ p Γ' := sorry

/-- Non-circular finiteness of the interpolation constant `M_Γ` (p. 254, NOTEBOOK N-08): if `Γ` is
interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then `interpConst φ p Γ < ∞`. -/
theorem interpConst_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hI : IsInterpolating φ p Γ) :
    interpConst φ p Γ < ∞ := sorry

/-- **Proposition 3 (p. 254):** Every interpolating sequence `Γ` for `𝓕^p_φ` (`1 ≤ p ≤ ∞`) is
uniformly separated. -/
theorem prop3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hI : IsInterpolating φ p Γ) :
    IsSeparated Γ := sorry

end BD
