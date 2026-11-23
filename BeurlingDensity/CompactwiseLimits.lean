import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations

/-!
# M06 — Beurling compactwise limits, Lemma 3, and Theorem 3

Properties of Fréchet distance and Beurling compactwise convergence `Q_j ⇀ Q`, sequential
compactness of closed subsets of `ℂ` and of the hull `W(Γ, φ)`, **Lemma 3** (stability of sampling
under compactwise limits for all `1 ≤ p ≤ ∞`, pp. 255–256), and **Theorem 3** (Beurling's
uniqueness characterization of `𝓕^∞_φ`-sampling sequences, p. 256).

See `blueprint/M06_CompactwiseLimits.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Beurling compactwise convergence and compactness -/

/-- Equivalence between Beurling's compactwise convergence `Q_j ⇀ Q` (for closed `Q`) and the
sequential Fell/Chabauty criterion: every point of `Q` is a limit of points in `Q_j`, and every
cluster point of a sequence in `Q_j` lies in `Q`. -/
theorem tendstoCompactwise_iff_fell {Qs : ℕ → Set ℂ} {Q : Set ℂ} (hQ : IsClosed Q) :
    TendstoCompactwise Qs Q ↔
      (∀ z ∈ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist z w < ε) ∧
      (∀ (σ : ℕ → ℕ) (w : ℕ → ℂ) (z : ℂ), StrictMono σ → (∀ j, w j ∈ Qs (σ j)) →
        Tendsto w atTop (𝓝 z) → z ∈ Q) := sorry

/-- Sequential compactness of closed subsets of `ℂ` under Beurling compactwise convergence. -/
theorem exists_subseq_tendstoCompactwise (Qs : ℕ → Set ℂ) :
    ∃ (σ : ℕ → ℕ) (Q : Set ℂ), StrictMono σ ∧ IsClosed Q ∧
      TendstoCompactwise (fun j ↦ Qs (σ j)) Q := sorry

/-- A compactwise limit of uniformly `δ`-separated sets is uniformly `δ`-separated. -/
theorem isSeparated_of_tendstoCompactwise {Qs : ℕ → Set ℂ} {Q : Set ℂ} (hQ : IsClosed Q)
    (hconv : TendstoCompactwise Qs Q) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j, ∀ a ∈ Qs j, ∀ b ∈ Qs j, a ≠ b → δ ≤ dist a b) :
    ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → δ ≤ dist a b := sorry

/-- Compactness of `W(Γ, φ)` (p. 255): every sequence `((Γ_j, φ_j))` in `WeakLimitSet μ Γ` has a
subsequence converging compactwise to an element of `WeakLimitSet μ Γ`. -/
theorem weakLimitSet_compact {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ)
    (ps : ℕ → Set ℂ × (ℂ → ℝ)) (hps : ∀ j, ps j ∈ WeakLimitSet μ Γ) :
    ∃ (σ : ℕ → ℕ) (Λ : Set ℂ) (ψ : ℂ → ℝ), StrictMono σ ∧ (Λ, ψ) ∈ WeakLimitSet μ Γ ∧
      TendstoCompactwise (fun j ↦ (ps (σ j)).1) Λ ∧
      TendstoLocallyUniformly (fun j ↦ (ps (σ j)).2) ψ atTop := sorry

/-! ### Lemma 3 and Theorem 3 (pp. 255–256) -/

/-- **Lemma 3 (pp. 255–256):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`) and `(Λ, ψ) ∈ W(Γ, φ)`, then `Λ` is a sampling sequence for `𝓕^p_ψ`. -/
theorem lemma3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ)
    {Λ : Set ℂ} {ψ : ℂ → ℝ} (hW : (Λ, ψ) ∈ WeakLimitSet μ Γ) :
    IsSampling ψ p Λ := sorry

/-- **Theorem 3 (p. 256):** A closed set `Γ ⊆ ℂ` is sampling for `𝓕^∞_φ` if and only if for every
`(Λ, ψ) ∈ W(Γ, φ)`, `Λ` is a set of uniqueness for `𝓕^∞_ψ`. -/
theorem theorem3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsClosed Γ) :
    IsSampling φ ∞ Γ ↔ ∀ p ∈ WeakLimitSet μ Γ, IsUniquenessSet p.2 ∞ p.1 := sorry

end BD
