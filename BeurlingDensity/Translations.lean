import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# M05 — Growth-normalized translates `φ_ζ` and the isometric translation operator `T_ζ`

Formalization of the first half of §4 (pp. 254–255) and the growth normalization at the start of §3
(pp. 250–251), using the corrected sign convention `Δ φ_ζ(z) = Δφ(z + ζ)` and
`(T_ζ f)(z) = e^{q(z, ζ)} f(z + ζ)` so that `Γ - ζ` pairs with `φ_ζ` (NOTEBOOK N-09).

See `blueprint/M05_Translations.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- The translated potential `φ_ζ = phiTrans μ ζ` is a bounded-Laplacian weight with Laplacian
`translateMeasure μ ζ` and the same bounds `m, M`. -/
theorem phiTrans_isBoundedLapWeight {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    IsBoundedLapWeight (phiTrans μ ζ) (translateMeasure μ ζ) m M := sorry

/-- Uniform growth bound `|φ_ζ(z)| ≤ C M (1 + |z|² log⁺ |z|)` (pp. 251, 254). -/
theorem phiTrans_growth {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ z : ℂ,
      |phiTrans μ ζ z| ≤ C * M * (1 + ‖z‖ ^ 2 * Real.log (max 1 ‖z‖)) := sorry

/-- Uniform equicontinuity (Lipschitz bound on every disc `closedBall 0 R`) of the family
`{phiTrans μ ζ : ζ ∈ ℂ}`. -/
theorem phiTrans_equicontinuous {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ ζ : ℂ, ∀ z w : ℂ, z ∈ closedBall 0 R → w ∈ closedBall 0 R →
      |phiTrans μ ζ z - phiTrans μ ζ w| ≤ L * dist z w := sorry

/-- Existence of the isometric translation operator `(T_ζ f)(z) = e^{q(z)} f(z + ζ)` from `𝓕^p_φ`
onto `𝓕^p_{φ_ζ}`, mapping `Γ` to `Γ - ζ` (pp. 254–255, corrected sign, NOTEBOOK N-09). -/
theorem exists_translation_holo {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ) := sorry

/-- The translation operator `f ↦ (z ↦ exp (q z) * f (z + ζ))` is an isometry `𝓕^p_φ → 𝓕^p_{φ_ζ}`
preserving both `fockNorm` and `seqNorm` on `(· - ζ) '' Γ`. -/
theorem translation_isometry {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {ζ : ℂ} {q : ℂ → ℂ}
    (hq_diff : Differentiable ℂ q) (hq : ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ))
    (p : ℝ≥0∞) (Γ : Set ℂ) (f : ℂ → ℂ) :
    fockNorm (phiTrans μ ζ) p (fun z ↦ Complex.exp (q z) * f (z + ζ)) = fockNorm φ p f ∧
      seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) (fun z ↦ Complex.exp (q z) * f (z + ζ)) =
        seqNorm φ p Γ f ∧
      (MemFock (phiTrans μ ζ) p (fun z ↦ Complex.exp (q z) * f (z + ζ)) ↔ MemFock φ p f) := sorry

/-- Sampling is preserved with the exact same constant under translation `(Γ, φ) ↦ (Γ - ζ, φ_ζ)`. -/
theorem isSampling_translate_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) (p : ℝ≥0∞) (Γ : Set ℂ) (C : ℝ≥0) :
    (∀ f : ℂ → ℂ, MemFock φ p f →
      (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f ≤ fockNorm φ p f) ∧
        fockNorm φ p f ≤ C * seqNorm φ p Γ f) ↔
    (∀ g : ℂ → ℂ, MemFock (phiTrans μ ζ) p g →
      (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) g ≤
          fockNorm (phiTrans μ ζ) p g) ∧
        fockNorm (phiTrans μ ζ) p g ≤ C * seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) g) := sorry

/-- Quadratic normalization identity: `(μ + c·vol)_ζ` shifts `phiTrans` by `+ c |z|²` (used in
Proposition 4 and Lemma 8). -/
theorem phiTrans_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 ≤ c) (ζ z : ℂ) :
    phiTrans (μ + ENNReal.ofReal c • volume) ζ z = phiTrans μ ζ z + c * ‖z‖ ^ 2 := sorry

/-- Normal-family compactness (Arzelà–Ascoli) for `{phiTrans μ (a j)}`: every sequence has a
subsequence converging locally uniformly to a weight `ψ` satisfying `IsBoundedLapWeight ψ ν m M`
for some `ν`. -/
theorem exists_subseq_phiTrans_tendsto {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (a : ℕ → ℂ) :
    ∃ (σ : ℕ → ℕ) (ψ : ℂ → ℝ) (ν : Measure ℂ), StrictMono σ ∧
      TendstoLocallyUniformly (fun j ↦ phiTrans μ (a (σ j))) ψ atTop ∧
      IsBoundedLapWeight ψ ν m M := sorry

/-- Any locally uniform limit of `phiTrans μ (a j)` is a bounded-Laplacian weight with the same
bounds `m, M`. -/
theorem exists_isBoundedLapWeight_of_tendstoLocallyUniformly {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {a : ℕ → ℂ} {ψ : ℂ → ℝ}
    (hψ : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ν : Measure ℂ, IsBoundedLapWeight ψ ν m M := sorry

end BD
