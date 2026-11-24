/-- **Theorem 1 (`1 ≤ p < ∞`, p. 249):** A sequence `Γ` is sampling for `𝓕^p_φ` if and only if it
is a finite union of uniformly separated sequences and contains a uniformly separated subsequence
`Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ) :
    IsSampling φ p Γ ↔
      IsFiniteUnionSeparated Γ ∧
        ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' := sorry

/-- **Theorem 1 (`p = ∞`, p. 249):** A sequence `Γ` is sampling for `𝓕^∞_φ` if and only if it
contains a uniformly separated subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ) :
    IsSampling φ ∞ Γ ↔ ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' := sorry

/-- **Theorem 2 (`1 ≤ p ≤ ∞`, p. 249):** A sequence `Γ` is interpolating for `𝓕^p_φ` if and only
if it is uniformly separated and satisfies `D^+_φ(Γ) < 2/π`. -/
theorem theorem2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (Γ : Set ℂ) :
    IsInterpolating φ p Γ ↔ IsSeparated Γ ∧ upperDensity μ Γ < criticalDensity := sorry

/-- **Theorem 3 (p. 256):** A closed set `Γ ⊆ ℂ` is sampling for `𝓕^∞_φ` if and only if for every
`(Λ, ψ) ∈ W(Γ, φ)`, `Λ` is a set of uniqueness for `𝓕^∞_ψ`. -/
theorem theorem3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (_hΓ : IsClosed Γ) :
    IsSampling φ ∞ Γ ↔ ∀ p ∈ WeakLimitSet μ Γ, IsUniquenessSet p.2 ∞ p.1 := sorry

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

/-- **Theorem B (Christ [4], p. 251):** Every bounded-Laplacian weight `(φ, μ)` has a Bergman
kernel `K` for `𝓕^2_φ` satisfying `|K(z, ζ)| ≤ C e^{φ(z) + φ(ζ) - ε |z - ζ|}`, with `C, ε > 0`
depending only on `m` and `M`. -/
theorem theoremB (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K ∧
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) := sorry

/-- Equivalence of sampling for `𝓕^∞_φ` and `𝓕^{∞,0}_φ` (p. 256, simplified via
`exists_l1_reproducing_of_isSamplingZero`, NOTEBOOK N-11). -/
theorem isSampling_top_iff_zero {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ) :
    IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ := sorry

/-- **§2 remark (pp. 249–250):** If `φ` satisfies positive disc mass and bounded local logarithmic
potential (`IsGenSubharmonicWeight`), then a disc average `ψ` satisfies `|φ - ψ| ≤ C` and
`IsBoundedLapWeight ψ ν m M` with unchanged uniform densities `D^±`. -/
theorem general_weight_reduction {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsGenSubharmonicWeight φ μ) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (m M C : ℝ),
      IsBoundedLapWeight ψ ν m M ∧
      (∀ z, |φ z - ψ z| ≤ C) ∧
      ∀ Γ : Set ℂ, lowerDensity ν Γ = lowerDensity μ Γ ∧ upperDensity ν Γ = upperDensity μ Γ :=
  sorry

/-- **Lemma 1 (pointwise estimate, p. 252):** For `f ∈ 𝓕^p_φ` (`1 ≤ p ≤ ∞`),
`|f(z)| ≤ C ‖f‖_{φ,p} e^{φ(z)}` with `C` depending only on `M`. -/
theorem lemma1_pointwise (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ p f := sorry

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

/-- **Proposition 1 (p. 253):** For `1 ≤ p < ∞`, the Plancherel–Pólya upper bound
`‖f|Γ‖_{φ,p} ≲ ‖f‖_{φ,p}` holds for all `f ∈ 𝓕^p_φ` if and only if `Γ` is a finite union of
uniformly separated sequences. -/
theorem prop1 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ) :
    (∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f) ↔
      IsFiniteUnionSeparated Γ := sorry

/-- **Proposition 2 (p. 253):** Every sampling sequence `Γ` for `𝓕^p_φ` (`1 ≤ p ≤ ∞`) contains a
uniformly separated subsequence `Γ' ⊆ Γ` which is also sampling for `𝓕^p_φ`. -/
theorem prop2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hS : IsSampling φ p Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ IsSampling φ p Γ' := sorry

/-- **Proposition 3 (p. 254):** Every interpolating sequence `Γ` for `𝓕^p_φ` (`1 ≤ p ≤ ∞`) is
uniformly separated. -/
theorem prop3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hI : IsInterpolating φ p Γ) :
    IsSeparated Γ := sorry

/-- **Lemma 3 (pp. 255–256):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`) and `(Λ, ψ) ∈ W(Γ, φ)`, then `Λ` is a sampling sequence for `𝓕^p_ψ`. -/
theorem lemma3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ)
    {Λ : Set ℂ} {ψ : ℂ → ℝ} (hW : (Λ, ψ) ∈ WeakLimitSet μ Γ) :
    IsSampling ψ p Λ := sorry

/-- **Lemma 4 (Ramanathan–Steger comparison lemma, pp. 256–258):** If `I` is an interpolating
sequence for `𝓕^2_φ` and `S` is a uniformly separated sampling sequence for `𝓕^2_φ`, then
`D^+_φ(I) ≤ D^+_φ(S)` and `D^-_φ(I) ≤ D^-_φ(S)`. -/
theorem lemma4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {I S : Set ℂ}
    (hI : IsInterpolating φ 2 I) (hsep : IsSeparated S) (hS : IsSampling φ 2 S) :
    upperDensity μ I ≤ upperDensity μ S ∧ lowerDensity μ I ≤ lowerDensity μ S := sorry

/-- **Corollary 1, sampling part (p. 258):** If `Γ` is a uniformly separated sampling sequence for
`𝓕^2_φ`, then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary1_sampling {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hS : IsSampling φ 2 Γ) :
    criticalDensity ≤ lowerDensity μ Γ := sorry

/-- **Corollary 1, interpolating part (p. 258):** If `Γ` is an interpolating sequence for `𝓕^2_φ`,
then `D^+_φ(Γ) ≤ 2/π`. -/
theorem corollary1_interp {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hI : IsInterpolating φ 2 Γ) :
    upperDensity μ Γ ≤ criticalDensity := sorry

/-- **Proposition 4 (pp. 258–259, NOTEBOOK N-17):** If `Γ` is a finite union of uniformly separated
sequences and is sampling for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then for every `0 < ε < m`, `Γ` is sampling
for `𝓕^2_{φ - ε|z|²}`. -/
theorem prop4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ) (hS : IsSampling φ p Γ)
    {ε : ℝ} (hε0 : 0 < ε) (hεm : ε < m) :
    IsSampling (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 Γ := sorry

/-- **Corollary 2 (p. 259):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`), then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ) :
    criticalDensity ≤ lowerDensity μ Γ := sorry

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

/-- **Lemma 8 (p. 264, NOTEBOOK N-22):** If `Γ` is a closed sampling sequence for `𝓕^∞_φ`, then
there exists `ε₀ > 0` such that `Γ` is sampling for `𝓕^∞_{φ + ε|z|²}` for all `0 < ε < ε₀`. -/
theorem lemma8 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsClosed Γ) (hS : IsSampling φ ∞ Γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsSampling (fun z ↦ φ z + ε * ‖z‖ ^ 2) ∞ Γ := sorry
