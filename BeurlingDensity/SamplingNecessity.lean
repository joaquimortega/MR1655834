import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits
import BeurlingDensity.NonstrictDensity
import BeurlingDensity.InterpNecessity
import BeurlingDensity.SamplingNecessity.PointRemovalAux

/-!
# M11 — Strict necessary conditions for sampling (Section 7, Lemma 8, Theorem 1 necessity)

Formalization of §7 (p. 264):
- **Lemma 8** (`𝓕^∞_φ` sampling stability under `+ ε |z|²`, with the missing quadratic Fock shift
  factor restored, NOTEBOOK N-22), yielding Theorem 1 necessity for `p = ∞`;
- Point removal from a sampling sequence for `1 ≤ p < ∞` (using the nonexistence of a sequence that
  is both sampling and interpolating, via M08 + M10, NOTEBOOK N-23);
- Reduction of `1 ≤ p < ∞` sampling to `p = ∞` sampling via Lemma 3, division by
  `(z - λ₁)(z - λ₂)(z - λ₃)`, and Theorem 3, yielding Theorem 1 necessity for `1 ≤ p < ∞`.

See `blueprint/M11_SamplingNecessity.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- **Lemma 8 (p. 264, NOTEBOOK N-22):** If `Γ` is a closed sampling sequence for `𝓕^∞_φ`, then
there exists `ε₀ > 0` such that `Γ` is sampling for `𝓕^∞_{φ + ε|z|²}` for all `0 < ε < ε₀`. -/
theorem lemma8 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsClosed Γ) (hS : IsSampling φ ∞ Γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsSampling (fun z ↦ φ z + ε * ‖z‖ ^ 2) ∞ Γ := sorry

/-- **Theorem 1, necessity for `p = ∞` (pp. 249, 264):** If `Γ` is sampling for `𝓕^∞_φ`, then `Γ`
contains a uniformly separated subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_top_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hS : IsSampling φ ∞ Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' := sorry

/-- No sequence is simultaneously sampling and interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`)
(consequence of Corollary 2 and Theorem 2 necessity, p. 264). -/
theorem not_isSampling_and_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (Γ : Set ℂ) :
    ¬ (IsSampling φ p Γ ∧ IsInterpolating φ p Γ) := sorry

/-- Point removal (p. 264, NOTEBOOK N-23): removing a single point from a sampling sequence for
`𝓕^p_φ` (`1 ≤ p < ∞`) yields another sampling sequence. -/
theorem isSampling_diff_singleton {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hS : IsSampling φ p Γ) (γ₀ : ℂ) :
    IsSampling φ p (Γ \ {γ₀}) :=
  isSampling_diff_singleton_of_not_interpolating hφ hp hp' hS
    (fun hI ↦ not_isSampling_and_isInterpolating hφ hp Γ ⟨hS, hI⟩) γ₀

/-- **Theorem 1, necessity for `1 ≤ p < ∞` (pp. 249, 264):** If `Γ` is sampling for `𝓕^p_φ`, then
`Γ` is a finite union of uniformly separated sequences and contains a uniformly separated
subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hS : IsSampling φ p Γ) :
    IsFiniteUnionSeparated Γ ∧ ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' :=
  sorry

end BD
