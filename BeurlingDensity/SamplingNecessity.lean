import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits
import BeurlingDensity.NonstrictDensity
import BeurlingDensity.InterpNecessity
import BeurlingDensity.SamplingNecessity.ReductionAux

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
    IsSampling φ p (Γ \ {γ₀}) := sorry

/-- **Theorem 1, necessity for `1 ≤ p < ∞` (pp. 249, 264):** If `Γ` is sampling for `𝓕^p_φ`, then
`Γ` is a finite union of uniformly separated sequences and contains a uniformly separated
subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hS : IsSampling φ p Γ) :
    IsFiniteUnionSeparated Γ ∧ ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' := by
  obtain ⟨Γ', hΓ'sub, hsep', hS'⟩ := prop2 hφ hp hS
  have hfin : IsFiniteUnionSeparated Γ := by
    refine (prop1 hφ hp hp' Γ).1 ?_
    obtain ⟨C, hC, hbd⟩ := hS
    refine ⟨C, fun f hf ↦ ?_⟩
    have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
    exact (ENNReal.inv_mul_le_iff hC0 ENNReal.coe_ne_top).1 ((hbd f hf).1 hp')
  have htop : IsSampling φ ∞ Γ' := by
    refine (theorem3 hφ (BOC.IsSeparated.isClosed hsep')).2 fun q hW ↦ ?_
    obtain ⟨Λ, ψ⟩ := q
    obtain ⟨hΛc, a, hconv, hψconv⟩ := hW
    obtain ⟨ν, hψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ hψconv
    obtain ⟨δ, hδ, hδsep⟩ := hsep'
    have hsepΛ : IsSeparated Λ := ⟨δ, hδ, isSeparated_of_tendstoCompactwise hΛc hconv hδ
      (fun j x hx y hy hxy ↦ by
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        have hne : x' ≠ y' := fun h ↦ hxy (by rw [h])
        simpa [dist_sub_right] using hδsep x' hx' y' hy' hne)⟩
    have hSΛ := lemma3 hφ hp ⟨δ, hδ, hδsep⟩ hS' ⟨hΛc, a, hconv, hψconv⟩
    exact isUniquenessSet_top_of_isSampling hψ hp hp' hsepΛ hSΛ
      (fun Γ₁ hΓ₁ γ₀ ↦ isSampling_diff_singleton hψ hp hp' hΓ₁ γ₀)
  obtain ⟨Γ'', h1, h2, h3⟩ := theorem1_top_necessity hφ htop
  exact ⟨hfin, Γ'', h1.trans hΓ'sub, h2, h3⟩

end BD
