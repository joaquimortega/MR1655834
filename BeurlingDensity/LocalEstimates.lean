import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Geometry.Separated

/-!
# M02 — Local holomorphic approximation, Lemma 1, Plancherel–Pólya, and completeness

Local holomorphic approximation with both value and derivative bounds, Lemma 1 (pointwise bound
and gradient/Lipschitz bound for `r ≥ 1`, plus a formal counterexample for `0 < r < 1` documenting
NOTEBOOK N-04), the complex local perturbation inequality (used in M09 to repair Lemma 6), the
Plancherel–Pólya inequalities (3.3)–(3.4), Banach completeness of `𝓕^p_φ`, and Montel normal
families.

See `blueprint/M02_LocalEstimates.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Local holomorphic approximation with derivative bound -/

/-- On a disc `ball a R ⊂ ball a R'` where `φ ∈ C²` has `|Δφ| ≤ M`, there is a holomorphic `h`
with `h a = 0`, `|φ - φ a - Re h| ≤ 32 M R R'`, and `‖∇(φ - Re h)‖ ≤ 16 M R'`. -/
theorem exists_local_holo_approx_deriv {φ : ℂ → ℝ} {a : ℂ} {R R' M : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hφ : ContDiffOn ℝ 2 φ (ball a R'))
    (hM : ∀ z ∈ ball a R', |paperLap φ z| ≤ M) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball a R) ∧ h a = 0 ∧
      (∀ z ∈ ball a R, |φ z - φ a - (h z).re| ≤ 32 * M * R * R') ∧
      (∀ z ∈ ball a R, ‖fderiv ℝ (fun w ↦ φ w - (h w).re) z‖ ≤ 16 * M * R') := sorry

/-! ### Local pointwise and complex perturbation estimates -/

/-- Local weighted `L^p` mean-value estimate on `ball a r` (`0 < r ≤ 1`), uniform in `a` and `φ`
with `IsBoundedLapWeight φ μ m M`. -/
theorem exists_local_pointwise_bound (M r : ℝ) (hM : 0 < M) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a r) →
        ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
          ENNReal.ofReal C *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (ball a r)) := sorry

/-- **Lemma 1 (pointwise estimate, p. 252):** For `f ∈ 𝓕^p_φ` (`1 ≤ p ≤ ∞`),
`|f(z)| ≤ C ‖f‖_{φ,p} e^{φ(z)}` with `C` depending only on `M`. -/
theorem lemma1_pointwise (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ p f := sorry

/-- Local complex perturbation bound (engine for both Lemma 1 gradient and the repaired Lemma 6):
for smooth `φ` with `|Δφ| ≤ M`, around any `a ∈ ℂ` there is `h` holomorphic on `ball a 2` with
`h a = 0` and `|φ w - φ a - (h w).re| ≤ 96 M` such that for any `f` holomorphic on `ball a 2` and
`w ∈ ball a (1 / 2)`, `|f w - f a · e^{h w}| e^{-φ w}` is controlled by `C(M) · |w - a|` times
the local `L^p` (or `L^∞`) norm of `f e^{-φ}` on `ball a 2`. -/
theorem exists_local_complex_perturbation (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ → (∀ z, |paperLap φ z| ≤ M) →
      ∀ a : ℂ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball a 2) ∧ h a = 0 ∧
        (∀ w ∈ ball a 2, |φ w - φ a - (h w).re| ≤ 96 * M) ∧
        (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 2) →
          ∀ w ∈ ball a (1 / 2),
            ENNReal.ofReal (‖f w - f a * Complex.exp (h w)‖ * Real.exp (-φ w)) ≤
              ENNReal.ofReal (C * dist w a) *
                (if p = ∞ then ⨆ ζ ∈ ball a 2, ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ))
                 else eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
                   (volume.restrict (ball a 2)))) := sorry

/-- **Lemma 1 (Lipschitz / oscillation form, corrected `r ≥ 1`):** For any `IsBoundedLapWeight`,
`1 ≤ p ≤ ∞`, `1 ≤ r`, and `f ∈ 𝓕^p_φ`, the weighted modulus `|f|^r e^{-rφ}` is uniformly Lipschitz
on unit balls with constant `C(M, r) ‖f‖^r_{φ,p}`. -/
theorem lemma1_lipschitz (M r : ℝ) (hM : 0 < M) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f →
        ∀ z w : ℂ, dist z w ≤ 1 →
          |‖f z‖ ^ r * Real.exp (-r * φ z) - ‖f w‖ ^ r * Real.exp (-r * φ w)| ≤
            C * (fockNorm φ p f).toReal ^ r * dist z w := sorry

/-- **Lemma 1 (gradient estimate, p. 252, corrected `r ≥ 1`):** For `C²` weight `φ` with
`0 < m ≤ Δφ ≤ M`, `1 ≤ p ≤ ∞`, `1 ≤ r`, `f ∈ 𝓕^p_φ`, and `f(z) ≠ 0`,
`‖∇(|f|^r e^{-rφ})(z)‖ ≤ C(M, r) ‖f‖^r_{φ,p}`. -/
theorem lemma1_grad (M r : ℝ) (hM : 0 < M) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (m : ℝ), ContDiff ℝ 2 φ → 0 < m →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f →
        ∀ z : ℂ, f z ≠ 0 →
          ‖fderiv ℝ (fun w ↦ ‖f w‖ ^ r * Real.exp (-r * φ w)) z‖ ≤
            C * (fockNorm φ p f).toReal ^ r := sorry

/-- **Counterexample to Lemma 1 for `0 < r < 1` (NOTEBOOK N-04):** With `φ(z) = |z|²` and
`f(z) = z ∈ 𝓕^p_φ`, `‖∇(|f|^r e^{-rφ})(z)‖` is unbounded as `z → 0`. -/
theorem lemma1_grad_false_of_lt_one {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MemFock (fun z : ℂ ↦ ‖z‖ ^ 2) p id ∧
      ∀ C : ℝ, ∃ z : ℂ, z ≠ 0 ∧
        C < ‖fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ r * Real.exp (-r * ‖w‖ ^ 2)) z‖ := sorry

/-! ### Plancherel–Pólya inequalities (3.3)–(3.4) (p. 253) -/

/-- **Equation (3.3), local form (uniform in `(φ, Γ)`):** For any `δ`-separated sequence `Γ`,
any weight with Laplacian upper bound `M`, and any `f` holomorphic on `⋃ γ ∈ Γ, ball γ 1`, the
weighted `ℓ^p` sum on `Γ` is controlled by `C(M, δ, p)` times the weighted `L^p` integral over
`⋃ γ ∈ Γ, ball γ 1`. -/
theorem plancherel_polya_local (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (Γ : Set ℂ), (∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b) →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (⋃ γ ∈ Γ, ball γ 1) →
        seqNorm φ p Γ f ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
            (volume.restrict (⋃ γ ∈ Γ, ball γ 1)) := sorry

/-- **Equation (3.3), global form (p. 253):** If `Γ` is a finite union of uniformly separated
sequences and `1 ≤ p < ∞`, then `‖f|Γ‖_{φ,p} ≤ C ‖f‖_{φ,p}` for all `f ∈ 𝓕^p_φ`. -/
theorem plancherel_polya {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsFiniteUnionSeparated Γ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f := sorry

/-- **Equation (3.4), oscillation-sum form (p. 253):** For a uniformly separated `Γ` and
`1 ≤ p < ∞`, perturbing each `γ ∈ Γ` to `q γ` within distance `η ≤ 1/2` satisfies
`∑_γ ||f(q γ)|^p e^{-pφ(q γ)} - |f(γ)|^p e^{-pφ(γ)}| ≤ C · η · ‖f‖^p_{φ,p}`. -/
theorem local_oscillation_sum {φ : ℂ → ℝ} {μ : Measure ℂ} {m M δ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ}
    (hδ : 0 < δ) (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ), 0 ≤ η → η ≤ 1 / 2 → ∀ (q : Γ → ℂ),
      (∀ γ : Γ, dist (q γ) γ ≤ η) → ∀ f : ℂ → ℂ, MemFock φ p f →
        ∑' γ : Γ, ENNReal.ofReal
          |‖f (q γ)‖ ^ p.toReal * Real.exp (-p.toReal * φ (q γ)) -
            ‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)| ≤
          ENNReal.ofReal (C * η) * fockNorm φ p f ^ p.toReal := sorry

/-! ### Completeness and Montel normal families -/

/-- Absolute series convergence in `𝓕^p_φ` (`1 ≤ p ≤ ∞`): if `∑' k, ‖f k‖_{φ,p} < ∞` with
`f k ∈ 𝓕^p_φ`, then `z ↦ ∑' k, f k z` defines an entire function in `𝓕^p_φ` with norm at most
`∑' k, ‖f k‖_{φ,p}`, and partial sums converge locally uniformly. -/
theorem fock_tsum_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {fs : ℕ → ℂ → ℂ} (hfs : ∀ k, MemFock φ p (fs k))
    (hsum : (∑' k, fockNorm φ p (fs k)) < ∞) :
    MemFock φ p (fun z ↦ ∑' k, fs k z) ∧
      fockNorm φ p (fun z ↦ ∑' k, fs k z) ≤ ∑' k, fockNorm φ p (fs k) ∧
      TendstoLocallyUniformly (fun N z ↦ ∑ k ∈ Finset.range N, fs k z)
        (fun z ↦ ∑' k, fs k z) atTop := sorry

/-- Montel compactness for weighted entire functions: if `φ_j → ψ` locally uniformly and
`‖f_j z‖ ≤ C e^{φ_j z}` for entire `f_j`, then a subsequence converges locally uniformly to an
entire `f` with `‖f z‖ ≤ C e^{ψ z}`. -/
theorem exists_subseq_tendstoLocallyUniformly_fock {φs : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ}
    (hφs : TendstoLocallyUniformly φs ψ atTop) (hψ : Continuous ψ)
    {fs : ℕ → ℂ → ℂ} (hfs : ∀ j, Differentiable ℂ (fs j))
    {C : ℝ} (hC : ∀ j z, ‖fs j z‖ ≤ C * Real.exp (φs j z)) :
    ∃ (σ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono σ ∧ Differentiable ℂ f ∧
      TendstoLocallyUniformly (fun j ↦ fs (σ j)) f atTop ∧
      ∀ z, ‖f z‖ ≤ C * Real.exp (ψ z) := sorry

end BD
