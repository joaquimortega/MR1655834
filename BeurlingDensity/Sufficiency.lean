import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.NonstrictDensity
import BeurlingDensity.InterpStability
import BeurlingDensity.InterpNecessity
import BeurlingDensity.SamplingNecessity

/-!
# M12 — Sufficiency for all `1 ≤ p ≤ ∞` and full Theorems 1 and 2

Extends the `p = 2` sufficiency results of Berndtsson–Ortega-Cerdà [1] (from M08) to all
`1 ≤ p ≤ ∞`:
- Interpolation sufficiency via Lemma 5 applied to `φ - ε|z|²`;
- Sampling sufficiency via the Gaussian-factor trick `f(w) e^{2ε w z̄ - ε|z|²}` on `φ + ε|z|²`
  (plus Plancherel–Pólya for the upper bound when `p < ∞`).
Combines necessity (M10–M11) and sufficiency to assemble the full iff statements **Theorem 1**
(`theorem1`, `theorem1_top`) and **Theorem 2** (`theorem2`).

See `blueprint/M12_Sufficiency.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- **Theorem 2, sufficiency (p. 249):** A uniformly separated sequence `Γ` with
`D^+_φ(Γ) < 2/π` is interpolating for `𝓕^p_φ` for every `1 ≤ p ≤ ∞`. -/
theorem theorem2_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hd : upperDensity μ Γ < criticalDensity) :
    IsInterpolating φ p Γ := sorry

/-- **Theorem 1, sufficiency for `p = ∞` (p. 249):** If `Γ` contains a uniformly separated
subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`, then `Γ` is sampling for `𝓕^∞_φ`. -/
theorem theorem1_top_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ}
    (hsub : ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ') :
    IsSampling φ ∞ Γ := sorry

/-- **Theorem 1, sufficiency for `1 ≤ p < ∞` (p. 249):** If `Γ` is a finite union of uniformly
separated sequences and contains a uniformly separated `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`, then `Γ`
is sampling for `𝓕^p_φ`. -/
theorem theorem1_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ)
    (hsub : ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ') :
    IsSampling φ p Γ := sorry

/-- **Theorem 1 (`1 ≤ p < ∞`, p. 249):** A sequence `Γ` is sampling for `𝓕^p_φ` if and only if it
is a finite union of uniformly separated sequences and contains a uniformly separated subsequence
`Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ) :
    IsSampling φ p Γ ↔
      IsFiniteUnionSeparated Γ ∧
        ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' :=
  ⟨theorem1_necessity hφ hp hp', fun ⟨hfin, hsub⟩ ↦ theorem1_sufficiency hφ hp hp' hfin hsub⟩

/-- **Theorem 1 (`p = ∞`, p. 249):** A sequence `Γ` is sampling for `𝓕^∞_φ` if and only if it
contains a uniformly separated subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ) :
    IsSampling φ ∞ Γ ↔ ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' :=
  ⟨theorem1_top_necessity hφ, theorem1_top_sufficiency hφ⟩

/-- **Theorem 2 (`1 ≤ p ≤ ∞`, p. 249):** A sequence `Γ` is interpolating for `𝓕^p_φ` if and only
if it is uniformly separated and satisfies `D^+_φ(Γ) < 2/π`. -/
theorem theorem2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsInterpolating φ p Γ ↔ IsSeparated Γ ∧ upperDensity μ Γ < criticalDensity :=
  ⟨theorem2_necessity hφ hp, fun ⟨hsep, hd⟩ ↦ theorem2_sufficiency hφ hp hsep hd⟩

end BD
