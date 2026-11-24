import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux

/-!
# M03 — Unified Delin–Berndtsson `∂̄`-engine, Theorems A & B, Bergman projection, and duality

From `BOC.hormander`, we prove the Delin–Berndtsson exponential-decay estimate for `L²`-minimal
solutions of `∂̄u = g` with compactly supported `g`, and derive:
1. **Theorem B** (Christ [4], p. 251): existence and off-diagonal exponential decay of the Bergman
   kernel `|K(z, ζ)| ≤ C e^{φ(z) + φ(ζ) - ε|z - ζ|}`, uniform in `m, M`, plus the diagonal lower
   bound `K(z, z) ≥ c e^{2φ(z)}` and uniform peak functions in `𝓕^p_φ` for all `1 ≤ p ≤ ∞`.
2. **Theorem A** (Christ [4], p. 251): weighted `L^p` `∂̄`-estimate `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ}‖_p`
   for all `1 ≤ p ≤ ∞`, uniform in `m, M` (via unit-square partition + local Cauchy transform +
   Delin–Berndtsson).
3. **Corollaries of Theorem B** (pp. 251–252): boundedness and reproducing property of the Bergman
   projection `P_φ : L^p_φ → 𝓕^p_φ` (`1 ≤ p ≤ ∞`), the Hahn–Banach `ℓ¹` reproducing formula, and
   the equivalence `IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ`.

See `blueprint/M03_BergmanAndDbar.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Weighted `L²(e^{-2φ})` exponential decay for the minimal solution of `∂̄u = g` when `g` is
supported in `ball ζ₀ r₀` (Delin–Berndtsson trick via `BOC.hormander`). -/
theorem delin_berndtsson_decay (m M r₀ : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hr₀ : 0 < r₀) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (ζ₀ : ℂ) (g : ℂ → ℂ), AEStronglyMeasurable g volume →
        (∀ z ∉ ball ζ₀ r₀, g z = 0) →
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
          (∀ f : ℂ → ℂ, MemFock φ 2 f →
            ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0) ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z ζ₀)) ≤
            ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) :=
  delin_berndtsson_decay_aux m M r₀ hm hmM hr₀

/-! ### Theorem B: Bergman kernel existence, decay, and uniform peak functions -/

/-- **Theorem B (Christ [4], p. 251):** Every bounded-Laplacian weight `(φ, μ)` has a Bergman
kernel `K` for `𝓕^2_φ` satisfying `|K(z, ζ)| ≤ C e^{φ(z) + φ(ζ) - ε |z - ζ|}`, with `C, ε > 0`
depending only on `m` and `M`. -/
theorem theoremB (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K ∧
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) := sorry

/-- Diagonal lower bound for the Bergman kernel: `K(z, z) ∈ ℝ` and `c e^{2φ(z)} ≤ Re K(z, z)`
uniformly in `z`, with `c > 0` depending only on `m, M`. -/
theorem bergmanKernel_diag_lower (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (K : ℂ → ℂ → ℂ), IsBergmanKernel φ K →
        ∀ z : ℂ, c * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).im = 0 := sorry

/-- Uniform peak functions in `𝓕^p_φ` (`1 ≤ p ≤ ∞`): there is `C > 0` (independent of `z`) such
that for every `z ∈ ℂ` there exists `f ∈ 𝓕^p_φ` with `f z = e^{φ(z)}` and `‖f‖_{φ,p} ≤ C`. -/
theorem exists_uniform_peak {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ z : ℂ, ∃ f : ℂ → ℂ,
      MemFock φ p f ∧ f z = (Real.exp (φ z) : ℂ) ∧ fockNorm φ p f ≤ C := sorry

/-! ### Theorem A: Weighted `L^p` estimates for `∂̄` (Christ [4], p. 251) -/

/-- **Theorem A (Christ [4], p. 251):** For `0 < m ≤ Δφ ≤ M` and any `1 ≤ p ≤ ∞`, the equation
`∂̄u = f` has a weak solution on `ℂ` with `‖u e^{-φ}‖_{L^p} ≤ C ‖f e^{-φ}‖_{L^p}`, where `C`
depends only on `m` and `M`. -/
theorem theoremA (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
          eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
            C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := sorry

/-! ### Bergman projection `P_φ` and `𝓕^∞` / `𝓕^{∞,0}` equivalence (pp. 251–252, 256, 259) -/

/-- The Bergman projection `P_φ f(z) = ∫_ℂ f(ζ) K(z, ζ) e^{-2φ(ζ)} dσ(ζ)` (§3, p. 251). -/
def bergmanProj (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)

/-- **Corollary (1) of Theorem B (p. 251):** `P_φ` projects `L^p_φ` boundedly onto `𝓕^p_φ` for
every `1 ≤ p ≤ ∞`, and satisfies `P_φ f = f` for all `f ∈ 𝓕^p_φ`. -/
theorem bergmanProj_projects {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) :
    ∃ C : ℝ≥0, ∀ (p : ℝ≥0∞), 1 ≤ p →
      (∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        MemFock φ p (bergmanProj φ K f) ∧
          fockNorm φ p (bergmanProj φ K f) ≤
            C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume) ∧
      (∀ f : ℂ → ℂ, MemFock φ p f → bergmanProj φ K f = f) := sorry

/-- Truncated Bergman projections approximate `f ∈ 𝓕^∞_φ` pointwise by functions in `𝓕^{∞,0}_φ`
with uniformly bounded `𝓕^∞_φ` norm. -/
theorem bergmanProj_indicator_approx {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {f : ℂ → ℂ} (hf : MemFock φ ∞ f) :
    ∃ C : ℝ≥0, (∀ R : ℝ, 0 < R →
      MemFockZero φ (bergmanProj φ K ((ball 0 R).indicator f)) ∧
      fockNorm φ ∞ (bergmanProj φ K ((ball 0 R).indicator f)) ≤ C * fockNorm φ ∞ f) ∧
      ∀ z : ℂ, Tendsto (fun R : ℝ ↦ bergmanProj φ K ((ball 0 R).indicator f) z) atTop (𝓝 (f z)) :=
  sorry

/-- Hahn–Banach `ℓ¹` reproducing formula (p. 259, extended to all `f ∈ 𝓕^∞_φ` via
`bergmanProj_indicator_approx`): if `Γ` is locally finite and sampling for `𝓕^{∞,0}_φ` with
constant `C`, then for each `z ∈ ℂ` there exist `g : Γ → ℂ` with `∑' γ, ‖g γ‖ ≤ C` such that
`f z e^{-φ z} = ∑' γ, g γ · f γ e^{-φ γ}` for every `f ∈ 𝓕^∞_φ`. -/
theorem exists_l1_reproducing_of_isSamplingZero {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)
    {C : ℝ≥0} (hS : ∀ f : ℂ → ℂ, MemFockZero φ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f) :
    ∀ z : ℂ, ∃ g : Γ → ℂ,
      (∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≤ C ∧
      ∀ f : ℂ → ℂ, MemFock φ ∞ f →
        f z * (Real.exp (-φ z) : ℂ) = ∑' γ : Γ, g γ * f γ * (Real.exp (-φ γ) : ℂ) := sorry

/-- Equivalence of sampling for `𝓕^∞_φ` and `𝓕^{∞,0}_φ` (p. 256, simplified via
`exists_l1_reproducing_of_isSamplingZero`, NOTEBOOK N-11). -/
theorem isSampling_top_iff_zero {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ) :
    IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ := sorry

end BD
