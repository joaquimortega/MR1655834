import BeurlingDensity.Defs
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Potential.Radial

/-!
# M01 — Weight regularization, Riesz–Jensen formula, and space/density transfer

Bridge between `BD` distributional weights (`IsBoundedLapWeight`, `IsGenSubharmonicWeight`) and
`BOC` smooth weights, smooth radial mollification `φ_δ = φ * η_δ`, the Riesz–Jensen formula,
equivalence of weighted Fock/sequence norms under bounded perturbations of `φ`, and the §2 remarks
on general weights with bounded local logarithmic potential.

See `blueprint/M01_Regularization.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Definitional bridges to `BOC` -/

/-- `BD.paperLap` coincides definitionally with `BOC.lap`. -/
theorem paperLap_eq_boc_lap (φ : ℂ → ℝ) (z : ℂ) : paperLap φ z = BOC.lap φ z := rfl

/-- `BD.dbar` coincides definitionally with `BOC.dbar`. -/
theorem dbar_eq_boc_dbar (f : ℂ → ℂ) (z : ℂ) : dbar f z = BOC.dbar f z := rfl

/-- `BD.IsWeakDbarSol` coincides definitionally with `BOC.IsWeakDbarSol`. -/
theorem isWeakDbarSol_iff_boc (Ω : Set ℂ) (u g : ℂ → ℂ) :
    IsWeakDbarSol Ω u g ↔ BOC.IsWeakDbarSol Ω u g := Iff.rfl

/-! ### Concrete weight constructors and witnesses -/

/-- A `C²` function with paper-Laplacian bounded between `0 < m ≤ M` defines a bounded-Laplacian
weight with measure `paperLap φ · dm`. -/
theorem isBoundedLapWeight_of_contDiff {φ : ℂ → ℝ} {m M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hm : 0 < m) (hmM : m ≤ M) (hbounds : ∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) :
    IsBoundedLapWeight φ (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap φ z)) m M := sorry

/-- Classical Fock weight `φ(z) = α |z|²` (`α > 0`): concrete witness for `IsBoundedLapWeight`. -/
theorem isBoundedLapWeight_quadratic {α : ℝ} (hα : 0 < α) :
    IsBoundedLapWeight (fun z ↦ α * ‖z‖ ^ 2) (ENNReal.ofReal α • volume) α α := sorry

/-- Adding `ε |z|²` (`ε ≥ 0`) shifts the Laplacian bounds by `+ε`. -/
theorem isBoundedLapWeight_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) :
    IsBoundedLapWeight (fun z ↦ φ z + ε * ‖z‖ ^ 2) (μ + ENNReal.ofReal ε • volume)
      (m + ε) (M + ε) := sorry

/-- Subtracting `ε |z|²` (`0 ≤ ε < m`) yields a bounded-Laplacian weight with bounds
`m - ε` and `M - ε` whose measure satisfies `ν + ε · vol = μ`. -/
theorem exists_isBoundedLapWeight_sub_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε0 : 0 ≤ ε) (hεm : ε < m) :
    ∃ ν : Measure ℂ, IsBoundedLapWeight (fun z ↦ φ z - ε * ‖z‖ ^ 2) ν (m - ε) (M - ε) ∧
      μ = ν + ENNReal.ofReal ε • volume := sorry

/-! ### Smooth radial mollification and Riesz–Jensen formula -/

/-- Smooth radial mollification of a bounded-Laplacian weight: for every `δ > 0`, there is a
smooth weight `ψ ∈ C^∞(ℂ)` with `0 ≤ ψ - φ ≤ M δ²`, `m ≤ Δψ ≤ M`, uniformly Lipschitz `Δψ`,
`BOC.GoodWeight (2ψ)`, and unchanged uniform densities `D^±`. -/
theorem exists_smooth_mollification {φ : ℂ → ℝ} {μ : Measure ℂ} {m M δ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hδ : 0 < δ) :
    ∃ ψ : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ z, m ≤ paperLap ψ z ∧ paperLap ψ z ≤ M) ∧
      (∃ L : ℝ, ∀ z w, |paperLap ψ z - paperLap ψ w| ≤ L * dist z w) ∧
      (∀ z, 0 ≤ ψ z - φ z ∧ ψ z - φ z ≤ M * δ ^ 2) ∧
      BOC.GoodWeight (fun z ↦ 2 * ψ z) ∧
      (∀ Γ : Set ℂ,
        lowerDensity (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)) Γ =
          lowerDensity μ Γ ∧
        upperDensity (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)) Γ =
          upperDensity μ Γ) := sorry

/-- The Riesz–Jensen formula for a bounded-Laplacian weight:
`circleAverage φ z R - φ z = (2 / π) ∫₀ᴿ (μ(D(z, s)) / s) ds`. -/
theorem riesz_jensen {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    Real.circleAverage φ z R - φ z =
      (2 / Real.pi) * ∫ s in Ioo 0 R, (μ (ball z s)).toReal / s := sorry

/-! ### Transfer under bounded weight perturbations -/

/-- If `|φ₁ - φ₂| ≤ C` with `φ₁, φ₂` measurable, then `‖f‖_{φ₁,p} ≤ e^C ‖f‖_{φ₂,p}`. -/
theorem fockNorm_le_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm φ₁ p f ≤ ENNReal.ofReal (Real.exp C) * fockNorm φ₂ p f := sorry

/-- If `|φ₁ - φ₂| ≤ C` with `φ₁, φ₂` measurable, then `𝓕^p_{φ₁} = 𝓕^p_{φ₂}`. -/
theorem memFock_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock φ₁ p f ↔ MemFock φ₂ p f := sorry

/-- If `|φ₁ - φ₂| ≤ C`, then `𝓕^{∞,0}_{φ₁} = 𝓕^{∞,0}_{φ₂}`. -/
theorem memFockZero_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (f : ℂ → ℂ) :
    MemFockZero φ₁ f ↔ MemFockZero φ₂ f := sorry

/-- If `|φ₁ - φ₂| ≤ C`, then `‖a|Γ‖_{φ₁,p} ≤ e^C ‖a|Γ‖_{φ₂,p}`. -/
theorem seqNorm_le_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) (a : ℂ → ℂ) :
    seqNorm φ₁ p Γ a ≤ ENNReal.ofReal (Real.exp C) * seqNorm φ₂ p Γ a := sorry

/-- Sampling is invariant under bounded measurable perturbations of the weight. -/
theorem isSampling_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsSampling φ₁ p Γ ↔ IsSampling φ₂ p Γ := sorry

/-- Sampling for `𝓕^{∞,0}` is invariant under bounded perturbations of the weight. -/
theorem isSamplingZero_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (Γ : Set ℂ) :
    IsSamplingZero φ₁ Γ ↔ IsSamplingZero φ₂ Γ := sorry

/-- Interpolation is invariant under bounded measurable perturbations of the weight. -/
theorem isInterpolating_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsInterpolating φ₁ p Γ ↔ IsInterpolating φ₂ p Γ := sorry

/-- Uniqueness sets are invariant under bounded measurable perturbations of the weight. -/
theorem isUniquenessSet_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsUniquenessSet φ₁ p Γ ↔ IsUniquenessSet φ₂ p Γ := sorry

/-! ### Density comparison under quadratic perturbations -/

/-- Lower density is always at most upper density. -/
theorem lowerDensity_le_upperDensity (μ : Measure ℂ) (Γ : Set ℂ) :
    lowerDensity μ Γ ≤ upperDensity μ Γ := sorry

/-- Adding `ε |z|²` scales `D⁻` down by at most `(1 + ε/M)⁻¹`:
`ENNReal.ofReal (1 + ε / M) * lowerDensity (μ + ε·vol) Γ ≤ lowerDensity μ Γ`. -/
theorem mul_lowerDensity_add_quadratic_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) (Γ : Set ℂ) :
    ENNReal.ofReal (1 + ε / M) * lowerDensity (μ + ENNReal.ofReal ε • volume) Γ ≤
      lowerDensity μ Γ := sorry

/-- Lower density for `μ + ε·vol` compared to `μ`:
`lowerDensity μ Γ ≤ ENNReal.ofReal (1 + ε / m) * lowerDensity (μ + ε·vol) Γ`. -/
theorem lowerDensity_le_mul_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) (Γ : Set ℂ) :
    lowerDensity μ Γ ≤
      ENNReal.ofReal (1 + ε / m) * lowerDensity (μ + ENNReal.ofReal ε • volume) Γ := sorry

/-- Subtracting `ε |z|²` (`0 ≤ ε < m`) increases `D⁺` by at most `m / (m - ε)`. -/
theorem upperDensity_sub_quadratic_le {φ : ℂ → ℝ} {μ ν : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε0 : 0 ≤ ε) (hεm : ε < m)
    (hμν : μ = ν + ENNReal.ofReal ε • volume) (Γ : Set ℂ) :
    upperDensity ν Γ ≤ ENNReal.ofReal (m / (m - ε)) * upperDensity μ Γ := sorry

/-! ### Section 2 remark: reduction of general weights (pp. 249–250) -/

/-- **§2 remark (pp. 249–250):** If `φ` satisfies positive disc mass and bounded local logarithmic
potential (`IsGenSubharmonicWeight`), then a disc average `ψ` satisfies `|φ - ψ| ≤ C` and
`IsBoundedLapWeight ψ ν m M` with unchanged uniform densities `D^±`. -/
theorem general_weight_reduction {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsGenSubharmonicWeight φ μ) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (m M C : ℝ),
      IsBoundedLapWeight ψ ν m M ∧
      (∀ z, |φ z - ψ z| ≤ C) ∧
      ∀ Γ : Set ℂ, lowerDensity ν Γ = lowerDensity μ Γ ∧ upperDensity ν Γ = upperDensity μ Γ :=
  sorry

end BD
