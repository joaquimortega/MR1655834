import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary

/-!
# M07 — Ramanathan–Steger comparison lemma (Lemma 4)

Hilbert-space frames and dual frames in `𝓕^2_φ`, the biorthogonal family for an interpolating
sequence in `𝓕^2_φ`, finite-dimensional trace comparison for `T = P_I P_S`, and **Lemma 4**
(pp. 256–258): if `I` is interpolating and `S` is uniformly separated sampling for `𝓕^2_φ`, then
`D^+_φ(I) ≤ D^+_φ(S)` and `D^-_φ(I) ≤ D^-_φ(S)`.

See `blueprint/M07_Comparison.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- **Lemma 4 (Ramanathan–Steger comparison lemma, pp. 256–258):** If `I` is an interpolating
sequence for `𝓕^2_φ` and `S` is a uniformly separated sampling sequence for `𝓕^2_φ`, then
`D^+_φ(I) ≤ D^+_φ(S)` and `D^-_φ(I) ≤ D^-_φ(S)`. -/
theorem lemma4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {I S : Set ℂ}
    (hI : IsInterpolating φ 2 I) (hsep : IsSeparated S) (hS : IsSampling φ 2 S) :
    upperDensity μ I ≤ upperDensity μ S ∧ lowerDensity μ I ≤ lowerDensity μ S := sorry

end BD
