# M00 — Statement-Level Definitions (`BeurlingDensity.Defs`)

- **Lean file:** `BeurlingDensity/Defs.lean`
- **Namespace:** `BD`
- **Paper reference:** J. Ortega-Cerdà and K. Seip, *Beurling-type density theorems for weighted $L^p$ spaces of entire functions*, J. Analyse Math. **75** (1998), 247–266, §§2–4 (pp. 248–256).
- **Notebook cross-references:** N-01 (distributional Laplacian in (2.1)), N-02 (general subharmonic weights), N-09 (corrected translation sign convention in §4), N-10 (closedness of compactwise limits in $W(\Gamma, \varphi)$).
- **Design constraint:** `BeurlingDensity/Defs.lean` imports **only `Mathlib`** so that it can be copied verbatim into the self-contained verification file `BDChallenge.lean` checked by `lake comparator`.

---

## 1. Dependencies

This is the root module (`M00`); it has no `BD.*` or `BOC.*` dependencies.

| Source | Declarations used | Role |
|---|---|---|
| Mathlib (`Analysis.Calculus.FDeriv`, `Analysis.Calculus.Laplacian`) | `fderiv`, `Laplacian.laplacian`, `ContDiff` | Wirtinger derivative `dbar`, paper Laplacian `paperLap` |
| Mathlib (`Topology.Support`, `MeasureTheory.Function.LocallyIntegrable`, `MeasureTheory.Integral.Bochner`) | `HasCompactSupport`, `tsupport`, `LocallyIntegrableOn`, `MeasureTheory.integral` | Weak $\bar\partial$-solutions `IsWeakDbarSol` and distributional Laplacian `IsSubharmonicWeight` |
| Mathlib (`MeasureTheory.Measure.MeasureSpace`, `MeasureTheory.Measure.Map`, `MeasureTheory.Function.LpSeminorm`) | `Measure`, `IsLocallyFiniteMeasure`, `volume`, `Measure.map`, `eLpNorm`, `MeasureTheory.lintegral` | Weighted norms `fockNorm`, translated measure `translateMeasure`, logarithmic potential in `IsGenSubharmonicWeight` |
| Mathlib (`Data.ENNReal`, `Data.Set.Card`, `Topology.MetricSpace.EMetricSpace`, `Order.LiminfLimsup`) | `ℝ≥0∞`, `ENNReal.ofReal`, `Set.encard`, `Metric.ball`, `Metric.infEDist`, `Filter.liminf`, `Filter.limsup`, `Filter.cocompact` | `seqNorm`, `interpConst`, `densityQuot`, `lowerDensity`, `upperDensity`, `frechetDist`, `MemFockZero` |
| Mathlib (`Analysis.Complex.Basic`, `Topology.UniformSpace.UniformConvergence`) | `Differentiable`, `Complex.conj`, `TendstoLocallyUniformly`, `frontier`, `IsCompact`, `IsClosed` | Entire functions, Bergman kernel symmetry, Beurling compactwise convergence `TendstoCompactwise`, hull `WeakLimitSet` |

---

## 2. Mathematical Conventions and Design Rationale

### 2.1 Wirtinger operator and paper Laplacian

We identify $\mathbb{C} \cong \mathbb{R}^2$ via $z = x + i y$, with Lebesgue area measure $d\sigma = dx\,dy$ (`MeasureTheory.volume` on `ℂ`). The real Fréchet derivative $Df(z) : \mathbb{C} \to_{\mathbb{R}} \mathbb{C}$ satisfies $Df(z)(1) = \partial_x f(z)$ and $Df(z)(i) = \partial_y f(z)$.

1. **Cauchy–Riemann operator:**
   $$\bar\partial f(z) = \frac{\partial f}{\partial \bar z}(z) := \frac{1}{2}\big(\partial_x f(z) + i\,\partial_y f(z)\big).$$
   A $C^1$ function $f$ is holomorphic ($\mathbb{C}$-differentiable) iff $\bar\partial f = 0$.
2. **Paper Laplacian (§2, p. 248):**
   $$\Delta \varphi := \frac{\partial^2 \varphi}{\partial z \partial \bar z} = \frac{1}{4}\left(\frac{\partial^2 \varphi}{\partial x^2} + \frac{\partial^2 \varphi}{\partial y^2}\right) = \frac{1}{4}\,\Delta_{\mathrm{std}} \varphi.$$
   With this normalization:
   - $\Delta(\alpha |z|^2) = \alpha$ (whereas $\Delta_{\mathrm{std}}(\alpha |z|^2) = 4\alpha$);
   - $\Delta(\log|z|) = \frac{\pi}{2}\delta_0$ and $\Delta(\log|z|^2) = \pi\delta_0$ (whereas $\Delta_{\mathrm{std}}(\log|z|) = 2\pi\delta_0$);
   - $\Delta\left(\frac{2}{\pi}\log|1 - z/w|\right) = \delta_w$ as distributions;
   - the critical Beurling density in Theorems 1 and 2 is $\frac{2}{\pi}$: for the classical Bargmann–Fock weight $\varphi(z) = \frac{\alpha}{2}|z|^2$, $\mu(D(z, r)) = \frac{\alpha}{2}\pi r^2$, so $n(z, r)/\mu(D(z, r)) > \frac{2}{\pi}$ reduces to Seip's classical condition $n(z, r)/(\pi r^2) > \alpha/\pi$.
   - This coincides definitionally with `BOC.lap` in the vendored Berndtsson–Ortega-Cerdà library (proved by `rfl` in M01).

### 2.2 Distributional subharmonic weights (N-01, N-02)

Mathlib has no Riesz-measure theory for general subharmonic functions. Following **NOTEBOOK N-01**, we represent a subharmonic weight as a pair $(\varphi, \mu)$ where $\varphi : \mathbb{C} \to \mathbb{R}$ is continuous and $\mu$ is a locally finite positive Borel measure on $\mathbb{C}$ satisfying the distributional identity
$$\int_{\mathbb{C}} \varphi(z)\,\Delta \chi(z)\,d\sigma(z) = \int_{\mathbb{C}} \chi(z)\,d\mu(z) \qquad \forall \chi \in C^\infty_c(\mathbb{C}, \mathbb{R}).$$
The standing hypothesis (2.1) of the paper ($0 < m \le \Delta\varphi \le M$) is formalized as `IsBoundedLapWeight φ μ m M`:
$$m\,\mathrm{vol}(E) \le \mu(E) \le M\,\mathrm{vol}(E) \qquad \text{for every measurable } E \subseteq \mathbb{C}.$$
No $C^2$ regularity is assumed on $\varphi$ in any main theorem; M01 constructs smooth radial mollifications $\psi_\delta \in C^\infty(\mathbb{C})$ with $0 \le \psi_\delta - \varphi \le M\delta^2$ and $m \le \Delta\psi_\delta \le M$ whenever $C^2$ calculus is needed.

For the §2 remark on general weights (pp. 249–250, **NOTEBOOK N-02**), `IsGenSubharmonicWeight φ μ` extends `IsSubharmonicWeight φ μ` (hence assumes `Continuous φ`, which restricts the §2 remark `general_weight_reduction` to *continuous* general subharmonic weights, since bounded local logarithmic potential alone does not force continuity; this has zero effect on any main theorem because `IsBoundedLapWeight` automatically implies $\varphi \in C^{1,\alpha} \subset C^0$) and encodes:
1. Uniformly positive disc mass at some radius $R > 0$: $\inf_{z \in \mathbb{C}} \mu(D(z, R)) \ge c > 0$.
2. Uniformly bounded local logarithmic potential:
   $$\sup_{z \in \mathbb{C}} \int_{D(z, 1)} \log\frac{1}{|z - \zeta|}\,d\mu(\zeta) \le C < \infty.$$
   Because `Real.log 0 = 0` in Lean, the integrand is explicitly defined as `if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)`. Since $\log(|z - \zeta|^{-1}) > 0$ on $D(z, 1) \setminus \{z\}$, this avoids the `log 0 = 0` junk value and forces $\mu(\{z\}) = 0$ for every $z \in \mathbb{C}$.

### 2.3 Weighted Fock and sequence spaces (`ℝ≥0∞`-valued norms)

All norms (`fockNorm`, `seqNorm`), counts, and densities (`densityQuot`, `lowerDensity`, `upperDensity`) take values in $\mathbb{R}_{\ge 0}^\infty$ (`ℝ≥0∞`) so that divergent integrals and sums evaluate to $\infty$ rather than `0`.

- For $p < \infty$, `fockNorm φ p f` is `eLpNorm (fun z ↦ f z * exp (-φ z)) p volume`. For $p = \infty$, it is the pointwise supremum `⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))` (which agrees with `eLpNorm ... ∞ volume` for every continuous—in particular, entire—function $f$, since every nonempty open set in $\mathbb{C}$ has positive Lebesgue measure).
- **Subtlety at $p = 0$:** All main theorems assume $1 \le p$. At $p = 0$, Lean evaluates `0.toReal = 0`, `1 / 0 = 0`, and `x ^ (0 : ℝ) = 1`, so `seqNorm φ 0 Γ a = 1` while `fockNorm φ 0 f = 0`. This causes no harm anywhere (even the perturbation lemmas in M01 hold unconditionally at $p = 0$).
- Sequences are modelled as subsets $\Gamma \subseteq \mathbb{C}$ (the paper considers sequences of distinct points; any repeated point would immediately violate both interpolation and the upper Plancherel–Pólya bound if counted with multiplicity, and is irrelevant for $p = \infty$).
- In `IsSampling φ p Γ`, the upper bound $\|f|\Gamma\|_{\varphi, p} \le C\|f\|_{\varphi, p}$ is guarded by `p ≠ ∞` because for $p = \infty$ the bound $\|f|\Gamma\|_{\varphi, \infty} \le \|f\|_{\varphi, \infty}$ holds automatically with constant $1$.
- `interpConst φ p Γ` is defined directly as the infimum in $\mathbb{R}_{\ge 0}^\infty$ of all valid interpolation constants $M$; finiteness of `interpConst` for interpolating sequences is proved non-circularly in M04 (`interpConst_lt_top`, **NOTEBOOK N-08**).

### 2.4 Translated weights and Beurling compactwise limits (N-09, N-10)

In §4 (pp. 254–255), the printed paper has a sign error (**NOTEBOOK N-09**): it defines $\varphi_\zeta$ with $\Delta\varphi(w - \zeta)$ and $(T_\zeta f)(z) = e^{q(z,\zeta)} f(z - \zeta)$, which pairs $\varphi_\zeta$ with $\Gamma + \zeta$ rather than $\Gamma - \zeta$. We repair this cleanly in `Defs.lean`:
- `translateMeasure μ ζ := Measure.map (fun w ↦ w - ζ) μ`, so for $\mu = g\,d\sigma$,
  $$\int f(u)\,d\mu_\zeta(u) = \int f(w - \zeta)\,g(w)\,d\sigma(w) = \int f(u)\,g(u + \zeta)\,d\sigma(u),$$
  meaning $\mu_\zeta$ has density $u \mapsto \Delta\varphi(u + \zeta)$.
- `phiTrans μ ζ z := (2 / π) ∫ w, phiKernel z w ∂(translateMeasure μ ζ)`, where
  $$\mathrm{phiKernel}(z, w) = \log\left|1 - \frac{z}{w}\right| + \mathbf{1}_{\{|w| \ge 1\}}\,\mathrm{Re}\left(\frac{z}{w} + \frac{1}{2}\left(\frac{z}{w}\right)^2\right).$$
  This satisfies $\Delta\varphi_\zeta(z) = \Delta\varphi(z + \zeta)$, so the translation operator $(T_\zeta f)(z) = e^{q(z, \zeta)} f(z + \zeta)$ is an isometry $\mathcal{F}^p_\varphi \to \mathcal{F}^p_{\varphi_\zeta}$ mapping $\Gamma$ to $\Gamma - \zeta$ throughout §§4–7.
- In `WeakLimitSet μ Γ`, we explicitly require `IsClosed p.1` (**NOTEBOOK N-10**) so that the compactwise limit $\Lambda$ of $\Gamma - a_j$ is uniquely determined.

---

## 3. Verbatim Lean Definitions (`BeurlingDensity/Defs.lean`)

### 3.1 Calculus and weak $\bar\partial$

```lean
/-- The Cauchy–Riemann operator `∂̄f = ½(∂f/∂x + i ∂f/∂y)`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- The paper's Laplacian `Δ = ∂²/∂z∂z̄ = ¼(∂²/∂x² + ∂²/∂y²)` (§2, p. 248). -/
def paperLap (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / 4 : ℝ) * Laplacian.laplacian φ z

/-- `u` solves `∂̄u = g` on the open set `Ω` in the sense of distributions: `u, g` are locally
integrable on `Ω` and `∫ u ∂̄α = -∫ g α` for every smooth compactly supported `α` in `Ω`. -/
def IsWeakDbarSol (Ω : Set ℂ) (u g : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = -∫ z, g z * α z
```

### 3.2 Subharmonic weights (§2, pp. 248–250)

```lean
/-- `φ` is a continuous subharmonic weight on `ℂ` whose distributional paper-Laplacian
`Δφ = ∂²φ/∂z∂z̄` equals the locally finite Borel measure `μ`. -/
structure IsSubharmonicWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  continuous : Continuous φ
  locallyFinite : IsLocallyFiniteMeasure μ
  laplacian_eq : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    ∫ z, φ z * paperLap χ z = ∫ z, χ z ∂μ

/-- Standing hypothesis (2.1) of the paper (p. 248): `φ` is subharmonic with distributional
paper-Laplacian `μ` satisfying `0 < m ≤ Δφ ≤ M`, i.e. `m · vol ≤ μ ≤ M · vol`. -/
structure IsBoundedLapWeight (φ : ℂ → ℝ) (μ : Measure ℂ) (m M : ℝ) : Prop where
  subharmonic : IsSubharmonicWeight φ μ
  hm : 0 < m
  hmM : m ≤ M
  measure_ge : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ μ E
  measure_le : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E

/-- More general weight class discussed in §2 (pp. 249–250): positive disc mass at some radius
`R > 0` and uniformly bounded local logarithmic potential. The pointwise `if ζ = z then ∞` avoids
the junk value `Real.log 0 = 0` and enforces `μ {z} = 0`. -/
structure IsGenSubharmonicWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  subharmonic : IsSubharmonicWeight φ μ
  pos_ball : ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ z : ℂ, ENNReal.ofReal c ≤ μ (ball z R)
  bdd_logPot : ∃ C : ℝ, ∀ z : ℂ,
    ∫⁻ ζ in ball z 1, (if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ∂μ ≤
      ENNReal.ofReal C
```

### 3.3 Weighted Fock spaces $\mathcal{F}^p_\varphi$ and sequence spaces $\ell^p_\varphi(\Gamma)$ (§2, pp. 248–249)

```lean
/-- The norm `‖f‖_{φ,p}` of `𝓕^p_φ` (§2, p. 248), `1 ≤ p ≤ ∞`:
`‖f‖_{φ,p} = (∫_ℂ |f|^p e^{-pφ} dσ)^{1/p}` for `p < ∞` and `sup_z |f(z)| e^{-φ(z)}` for `p = ∞`. -/
def fockNorm (φ : ℂ → ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
  else eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume

/-- Membership in `𝓕^p_φ`: `f` is entire and `‖f‖_{φ,p} < ∞`. -/
def MemFock (φ : ℂ → ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ fockNorm φ p f < ∞

/-- The closed subspace `𝓕^{∞,0}_φ ⊆ 𝓕^∞_φ` of entire functions with `|f(z)| e^{-φ(z)} → 0`
as `|z| → ∞` (§3, p. 252). -/
def MemFockZero (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  MemFock φ ∞ f ∧ Tendsto (fun z ↦ ‖f z‖ * Real.exp (-φ z)) (cocompact ℂ) (𝓝 0)

/-- The sequence norm `‖a|Γ‖_{φ,p}` of `ℓ^p_φ(Γ)` (§2, pp. 248–249), `1 ≤ p ≤ ∞`. -/
def seqNorm (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) (a : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ γ ∈ Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))
  else (∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal) ^ (1 / p.toReal)

/-- `Γ` is *sampling* for `𝓕^p_φ` (§2, p. 249): `‖f|Γ‖_{φ,p} ≃ ‖f‖_{φ,p}` for `f ∈ 𝓕^p_φ`.
For `p = ∞` the upper bound `‖f|Γ‖_{φ,∞} ≤ ‖f‖_{φ,∞}` is automatic. -/
def IsSampling (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, MemFock φ p f →
    (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f ≤ fockNorm φ p f) ∧
      fockNorm φ p f ≤ C * seqNorm φ p Γ f

/-- `Γ` is *sampling* for `𝓕^{∞,0}_φ` (§4, p. 256). -/
def IsSamplingZero (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, MemFockZero φ f →
    fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f

/-- `Γ` is *interpolating* for `𝓕^p_φ` (§2, p. 249): every datum with `‖a|Γ‖_{φ,p} < ∞` is
the restriction to `Γ` of some `f ∈ 𝓕^p_φ`. -/
def IsInterpolating (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) : Prop :=
  ∀ a : ℂ → ℂ, seqNorm φ p Γ a < ∞ → ∃ f : ℂ → ℂ, MemFock φ p f ∧ ∀ γ ∈ Γ, f γ = a γ

/-- The interpolation constant `M_Γ` of `Γ` in `𝓕^p_φ` (§3, p. 254). -/
def interpConst (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) : ℝ≥0∞ :=
  sInf {M : ℝ≥0∞ | ∀ a : ℂ → ℂ, seqNorm φ p Γ a < ∞ →
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ γ ∈ Γ, f γ = a γ) ∧
      fockNorm φ p f ≤ M * seqNorm φ p Γ a}

/-- `Γ` is a *linear interpolating sequence* for `𝓕^p_φ` with constant at most `C` (§6, p. 260):
there is a bounded linear operator `L : ℓ^p_φ(Γ) → 𝓕^p_φ` solving the interpolation problem. -/
def IsLinearInterpolatingWith (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) (C : ℝ≥0) : Prop :=
  ∃ L : (ℂ → ℂ) → (ℂ → ℂ),
    (∀ a b, (∀ γ ∈ Γ, a γ = b γ) → L a = L b) ∧
    (∀ a b, seqNorm φ p Γ a < ∞ → seqNorm φ p Γ b < ∞ →
      ∀ z, L (a + b) z = L a z + L b z) ∧
    (∀ (c : ℂ) a, seqNorm φ p Γ a < ∞ → ∀ z, L (c • a) z = c * L a z) ∧
    (∀ a, seqNorm φ p Γ a < ∞ →
      MemFock φ p (L a) ∧ (∀ γ ∈ Γ, L a γ = a γ) ∧
        fockNorm φ p (L a) ≤ C * seqNorm φ p Γ a)

/-- `Γ` is a *set of uniqueness* for `𝓕^p_φ` (§4, p. 256). -/
def IsUniquenessSet (φ : ℂ → ℝ) (p : ℝ≥0∞) (Γ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemFock φ p f → (∀ γ ∈ Γ, f γ = 0) → f = 0
```

### 3.4 Separation and Beurling-type densities (§2, p. 249)

```lean
/-- `Γ` is *uniformly separated*: `inf_{a ≠ b ∈ Γ} |a - b| > 0` (§2, p. 249). -/
def IsSeparated (Γ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b

/-- `Γ` is a finite union of uniformly separated sequences (§2, Theorem 1). -/
def IsFiniteUnionSeparated (Γ : Set ℂ) : Prop :=
  ∃ (n : ℕ) (Γs : Fin n → Set ℂ), (∀ i, IsSeparated (Γs i)) ∧ Γ = ⋃ i, Γs i

/-- The density quotient `n(z, r) / ∫_{D(z, r)} Δφ` (§2, p. 249). -/
def densityQuot (μ : Measure ℂ) (Γ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ((Γ ∩ ball z r).encard : ℝ≥0∞) / μ (ball z r)

/-- The *lower uniform density* `D⁻_φ(Γ) = liminf_{r → ∞} inf_{z ∈ ℂ} n(z, r) / μ(D(z, r))`
(§2, p. 249). -/
def lowerDensity (μ : Measure ℂ) (Γ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z : ℂ, densityQuot μ Γ r z) atTop

/-- The *upper uniform density* `D⁺_φ(Γ) = limsup_{r → ∞} sup_{z ∈ ℂ} n(z, r) / μ(D(z, r))`
(§2, p. 249). -/
def upperDensity (μ : Measure ℂ) (Γ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z : ℂ, densityQuot μ Γ r z) atTop

/-- The critical density `2 / π` of Theorems 1 and 2 (p. 249). -/
def criticalDensity : ℝ≥0∞ :=
  ENNReal.ofReal (2 / Real.pi)
```

### 3.5 Bergman kernel (§3, Theorem B, p. 251)

```lean
/-- `K : ℂ → ℂ → ℂ` is the Bergman (reproducing) kernel of `𝓕^2_φ` (§3, Theorem B). -/
def IsBergmanKernel (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) : Prop :=
  (∀ ζ : ℂ, MemFock φ 2 (fun z ↦ K z ζ)) ∧
  (∀ z ζ : ℂ, K z ζ = conj (K ζ z)) ∧
  (∀ f : ℂ → ℂ, MemFock φ 2 f → ∀ z : ℂ,
    f z = ∫ ζ, K z ζ * f ζ * (Real.exp (-2 * φ ζ) : ℂ))
```

### 3.6 Translated weights and Beurling compactwise limits (§4, pp. 254–255)

```lean
/-- The kernel `log |1 - z/w| + Re(z/w + ½(z/w)²) · 1_{|w| ≥ 1}` of §§3–4 (pp. 251, 254). -/
def phiKernel (z w : ℂ) : ℝ :=
  Real.log ‖1 - z / w‖ + if 1 ≤ ‖w‖ then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0

/-- The translated Laplacian measure `μ_ζ = (w ↦ w - ζ)_* μ`, whose density (when `μ = Δφ dσ`)
is `w ↦ Δφ(w + ζ)` (correcting the sign slip on p. 254 so that `Γ - ζ` pairs with `φ_ζ`). -/
def translateMeasure (μ : Measure ℂ) (ζ : ℂ) : Measure ℂ :=
  Measure.map (fun w : ℂ ↦ w - ζ) μ

/-- The growth-normalized translated weight `φ_ζ` of §4 (p. 254, corrected sign):
`Δ φ_ζ(z) = Δφ(z + ζ)` and `|φ_ζ(z)| ≲ 1 + |z|² log⁺ |z|` uniformly in `ζ`. -/
def phiTrans (μ : Measure ℂ) (ζ : ℂ) (z : ℂ) : ℝ :=
  (2 / Real.pi) * ∫ w, phiKernel z w ∂(translateMeasure μ ζ)

/-- The Fréchet (Hausdorff) distance `[Q, R]` between two subsets of `ℂ` (§4, p. 255). -/
def frechetDist (Q R : Set ℂ) : ℝ≥0∞ :=
  max (⨆ z ∈ Q, infEDist z R) (⨆ z ∈ R, infEDist z Q)

/-- Beurling compactwise convergence `Q_j ⇀ Q` (§4, p. 255): for every compact `D ⊆ ℂ`,
`[(Q_j ∩ D) ∪ ∂D, (Q ∩ D) ∪ ∂D] → 0`. -/
def TendstoCompactwise (Qs : ℕ → Set ℂ) (Q : Set ℂ) : Prop :=
  ∀ D : Set ℂ, IsCompact D →
    Tendsto (fun j ↦ frechetDist ((Qs j ∩ D) ∪ frontier D) ((Q ∩ D) ∪ frontier D)) atTop (𝓝 0)

/-- The hull `W(Γ, φ)` of compactwise limits `(Λ, ψ)` of `(Γ - a_j, φ_{a_j})` (§4, p. 255).
The limit set `Λ` is required to be closed so that it is uniquely determined by compactwise
convergence. -/
def WeakLimitSet (μ : Measure ℂ) (Γ : Set ℂ) : Set (Set ℂ × (ℂ → ℝ)) :=
  {p | IsClosed p.1 ∧ ∃ a : ℕ → ℂ,
    TendstoCompactwise (fun j ↦ (· - a j) '' Γ) p.1 ∧
    TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) p.2 atTop}
```
