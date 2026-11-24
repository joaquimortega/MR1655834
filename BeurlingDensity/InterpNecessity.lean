import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BasicNecessary
import BeurlingDensity.InterpStability
import BeurlingDensity.InterpNecessity.ConvolutionAux

/-!
# M10 — Strict necessary conditions for interpolation (Section 6, Theorem 2 necessity)

Applies Jensen's formula (`AnalyticOnNhd.circleAverage_log_norm`), the Riesz–Jensen formula (M01),
and the repaired perturbation/extension lemmas (M09) to establish inequality (6.1) (with fixed `δ`
independent of `ε, R` and the missing `+ log R` restored, NOTEBOOK N-19, N-21), followed by
convolution with a large disc (with `τ > 4 M`, NOTEBOOK N-21) to prove `D^+_φ(Γ) < 2/π` for all
`1 ≤ p ≤ ∞`.

See `blueprint/M10_InterpNecessity.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- **Inequality (6.1) (pp. 262–263, repaired, NOTEBOOK N-19 & N-21):** For an interpolating
sequence `Γ` in `𝓕^p_φ` (`1 ≤ p ≤ ∞`), there exist fixed `δ > 0` and `K > 0` such that for all
`R ≥ 4`, `0 < ε ≤ 1/2`, and `z ∈ ℂ`,
`∫₂ᴿ (n(z, s) / s) ds ≤ (1 - δ/R) (2/π) ∫₀ᴿ ((μ(D(z, s)) + ε π s²) / s) ds + K log(1/ε) + log R`. -/
theorem jensen_density_bound {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
      ∀ (R ε : ℝ), 4 ≤ R → 0 < ε → ε ≤ 1 / 2 → ∀ z : ℂ,
        ∫ s in Ioo 2 R, ((Γ ∩ ball z s).ncard : ℝ) / s ≤
          (1 - δ / R) * (2 / Real.pi) *
            (∫ s in Ioo 0 R, ((μ (ball z s)).toReal + ε * Real.pi * s ^ 2) / s) +
          K * Real.log (1 / ε) + Real.log R := sorry

/-- **Theorem 2, necessity (pp. 249, 259–264):** If `Γ` is interpolating for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`), then `Γ` is uniformly separated and `D^+_φ(Γ) < 2/π`. -/
theorem theorem2_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    IsSeparated Γ ∧ upperDensity μ Γ < criticalDensity := by
  have hsep := prop3 hφ hp hI
  refine ⟨hsep, ?_⟩
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  have : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_of_le hφ.measure_le
  obtain ⟨δ, K, hδ, -, hK, hJ⟩ := jensen_density_bound hφ hp hI
  obtain ⟨r₀, hr₀, hτ⟩ := exists_large_tau (M := M) hδ hφ.hm hK
  exact upperDensity_lt_of_pointwise hM hφ.measure_le hsep (r₀ := r₀) (by linarith) hτ
    fun w ↦ pointwise_of_jensen hφ.hm hM.le hφ.measure_le hφ.measure_ge hδ hJ hr₀ w

end BD
