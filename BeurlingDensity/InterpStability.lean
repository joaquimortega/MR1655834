import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary

/-!
# M09 — Interpolation stability (Lemmas 5, 6, 7)

Formalization of the stability results of §6 (pp. 260–262):
- **Lemma 5** (p. 260, corrected for `0 < ε ≤ 1` and generalized to any target exponent `1 ≤ p' ≤ ∞`,
  NOTEBOOK N-18);
- **Lemma 6** (pp. 261–262, repaired via complex local derivatives to hold directly for any
  interpolating sequence in `𝓕^p_φ` without linearity or `+ε|z|²`, NOTEBOOK N-19);
- **Lemma 7** (p. 262, both the uniform single-point vanishing function needed in M10 and the full
  interpolation statement for `Γ ∪ {γ}` with `0 < ε ≤ 1`, NOTEBOOK N-20).

See `blueprint/M09_InterpStability.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- **Lemma 5 (p. 260, corrected `0 < ε ≤ 1`, generalized to all `1 ≤ p' ≤ ∞`, NOTEBOOK N-18):**
If `Γ` is interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then there is `K : ℝ≥0` such that for every
`1 ≤ p'` and every `0 < ε ≤ 1`, `Γ` is a linear interpolating sequence for `𝓕^{p'}_{φ + ε|z|²}`
with constant at most `K / ε`. -/
theorem lemma5 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (p' : ℝ≥0∞), 1 ≤ p' → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      IsLinearInterpolatingWith (fun z ↦ φ z + ε * ‖z‖ ^ 2) p' Γ (K * (Real.toNNReal ε)⁻¹) :=
  sorry

/-- **Lemma 6 (pp. 261–262, repaired nonlinear stability directly in `𝓕^p_φ`, NOTEBOOK N-19):**
If `Γ` is interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then there exist `δ > 0` and `C : ℝ≥0` such
that any perturbation `e : Γ → ℂ` with `dist (e γ) γ < δ` for all `γ ∈ Γ` is injective and yields
an interpolating sequence `Set.range e` for `𝓕^p_φ` with `interpConst φ p (Set.range e) ≤ C`. -/
theorem lemma6 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    ∃ (δ : ℝ) (C : ℝ≥0), 0 < δ ∧ 0 < C ∧ ∀ e : Γ → ℂ, (∀ γ : Γ, dist (e γ) γ < δ) →
      Function.Injective e ∧ IsInterpolating φ p (Set.range e) ∧
        interpConst φ p (Set.range e) ≤ C := sorry

/-- Uniform single-point vanishing function (proof of Lemma 7, p. 262): the constant `K` depends
only on `(φ, p, η, C₀, δ)`, uniformly across all `η`-separated sets `Γ'` with
`interpConst φ p Γ' ≤ C₀` and all `γ` at distance `≥ δ` from `Γ'`. -/
theorem lemma7_function_uniform {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (C₀ : ℝ≥0) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (Γ' : Set ℂ),
      (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → η ≤ dist a b) →
      interpConst φ p Γ' ≤ C₀ →
      ∀ (γ : ℂ), (∀ γ' ∈ Γ', δ ≤ dist γ γ') →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ f : ℂ → ℂ,
          MemFock (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p f ∧
          f γ = (Real.exp (φ γ) : ℂ) ∧
          (∀ γ' ∈ Γ', f γ' = 0) ∧
          fockNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p f ≤
            K * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := sorry

/-- **Lemma 7 (p. 262, corrected `0 < ε ≤ 1`, NOTEBOOK N-20):** If `Γ` is interpolating for `𝓕^p_φ`
and `dist γ γ' ≥ δ > 0` for all `γ' ∈ Γ`, then for `0 < ε ≤ 1`, `Γ ∪ {γ}` is interpolating for
`𝓕^p_{φ + ε|z - γ|²}` with interpolation constant at most `K / ε^{3/2}`. -/
theorem lemma7 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (γ : ℂ), (∀ γ' ∈ Γ, δ ≤ dist γ γ') →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        IsInterpolating (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (insert γ Γ) ∧
        interpConst (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (insert γ Γ) ≤
          K * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) := sorry

end BD
