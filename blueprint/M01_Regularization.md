# M01 — Weight Regularization, Riesz–Jensen Formula, and Space/Density Transfer (`BeurlingDensity.Regularization`)

- **Lean file:** `BeurlingDensity/Regularization.lean`
- **Namespace:** `BD`
- **Paper reference:** §2 (pp. 248–250): standing weight hypothesis (2.1), smooth/Lipschitz regularization, and the general-weight remark.
- **Notebook cross-references:** N-01 (distributional Laplacian in (2.1)), N-02 (general subharmonic weights with positive disc mass and bounded local log potential, plus smooth radial mollification).

---

## 1. Dependencies

| Source | Declarations used | Role |
|---|---|---|
| `BD` (M00: `Defs.lean`) | `paperLap`, `dbar`, `IsWeakDbarSol`, `IsSubharmonicWeight`, `IsBoundedLapWeight`, `IsGenSubharmonicWeight`, `fockNorm`, `MemFock`, `MemFockZero`, `seqNorm`, `IsSampling`, `IsSamplingZero`, `IsInterpolating`, `IsUniquenessSet`, `densityQuot`, `lowerDensity`, `upperDensity` | All definitions bridged, regularized, and transferred |
| `BOC` (`BerndtssonOrtegaCerda.Defs`) | `BOC.lap`, `BOC.dbar`, `BOC.IsWeakDbarSol`, `BOC.GoodWeight` | Definitional bridges and target weight class `BOC.GoodWeight (2ψ)` |
| `BOC` (`BerndtssonOrtegaCerda.Calculus.Wirtinger`) | `BOC.integral_mul_lap`, `BOC.lap_const_mul_normSq`, `BOC.lap_comp_sub`, `BOC.lap_const_mul`, `BOC.lap_add` | Integration by parts for `paperLap` on $C^2$ weights; Laplacian of $\alpha|z|^2$ and $2\psi$ |
| `BOC` (`BerndtssonOrtegaCerda.Calculus.Polar`) | `BOC.integral_eq_integral_circleAverage`, `BOC.setIntegral_ball_eq_intervalIntegral_circleAverage`, `BOC.lintegral_ball_comp_norm_sub`, `BOC.volume_ball_complex` | Polar integration of radial kernels and circle averages |
| `BOC` (`BerndtssonOrtegaCerda.Potential.Radial`) | `BOC.IsProfile`, `BOC.massFn`, `BOC.gFn`, `BOC.sFn`, `BOC.kernel`, `BOC.sFun`, `BOC.contDiff_kernel`, `BOC.kernel_nonneg`, `BOC.kernel_eq_zero`, `BOC.integral_kernel`, `BOC.kernel_le_indicator`, `BOC.indicator_le_kernel`, `BOC.contDiff_sFun`, `BOC.sFun_of_ge`, `BOC.lap_sFun_normSq`, `BOC.sFun_le_sFun`, `BOC.IsProfile.contDiff_sFn`, `BOC.IsProfile.sFn_eq_of_le`, `BOC.IsProfile.sFn_of_ge`, `BOC.IsProfile.lap_sFn_normSq`, `BOC.sFn_le_sFn_of_gFn_le` | Smooth radial mollifiers $\eta_\delta$ and their compactly supported radial logarithmic potentials $V_\delta$ |
| Mathlib | `Measure.withDensity`, `Measure.rnDeriv`, `Measure.withDensity_rnDeriv_eq`, `Measure.AbsolutelyContinuous`, `integral_withDensity_eq_integral_toReal_smul`, `HasCompactSupport.contDiff_convolution_right`, `Real.circleAverage`, `lintegral_prod`, `integral_integral_swap`, `tendsto_integral_of_dominated_convergence`, `eLpNorm_mono_eNorm`, `eLpNorm_of_not_aestronglyMeasurable`, `Filter.liminf_le_limsup`, `Filter.Tendsto.liminf_eq` | Radon–Nikodym subtraction of $\varepsilon\,\mathrm{vol}$, convolution smoothness, Tonelli/Fubini, dominated convergence, `liminf`/`limsup` calculus in `ℝ≥0∞` |

---

## 2. Detailed Proofs

### 2.1 Definitional bridges to `BOC`

```lean
theorem paperLap_eq_boc_lap (φ : ℂ → ℝ) (z : ℂ) : paperLap φ z = BOC.lap φ z := rfl

theorem dbar_eq_boc_dbar (f : ℂ → ℂ) (z : ℂ) : dbar f z = BOC.dbar f z := rfl

theorem isWeakDbarSol_iff_boc (Ω : Set ℂ) (u g : ℂ → ℂ) :
    IsWeakDbarSol Ω u g ↔ BOC.IsWeakDbarSol Ω u g := Iff.rfl
```

**Proof.** Immediate by reflexivity (`rfl` / `Iff.rfl`), since the definitions in `BeurlingDensity/Defs.lean` and `BerndtssonOrtegaCerda/Defs.lean` are syntactically identical. $\square$

---

### 2.2 Concrete weight constructors and quadratic shifts

```lean
theorem isBoundedLapWeight_of_contDiff {φ : ℂ → ℝ} {m M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hm : 0 < m) (hmM : m ≤ M) (hbounds : ∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) :
    IsBoundedLapWeight φ (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap φ z)) m M

theorem isBoundedLapWeight_quadratic {α : ℝ} (hα : 0 < α) :
    IsBoundedLapWeight (fun z ↦ α * ‖z‖ ^ 2) (ENNReal.ofReal α • volume) α α

theorem isBoundedLapWeight_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) :
    IsBoundedLapWeight (fun z ↦ φ z + ε * ‖z‖ ^ 2) (μ + ENNReal.ofReal ε • volume)
      (m + ε) (M + ε)

theorem exists_isBoundedLapWeight_sub_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε0 : 0 ≤ ε) (hεm : ε < m) :
    ∃ ν : Measure ℂ, IsBoundedLapWeight (fun z ↦ φ z - ε * ‖z‖ ^ 2) ν (m - ε) (M - ε) ∧
      μ = ν + ENNReal.ofReal ε • volume
```

**Proof of `isBoundedLapWeight_of_contDiff`.**
Set $\rho(z) := \mathrm{ENNReal.ofReal}(\mathrm{paperLap}\,\varphi\,z)$ and $\mu := \mathrm{volume.withDensity}\,\rho$.
1. `continuous`: $\varphi \in C^2$ is continuous.
2. `measure_ge` and `measure_le`: Since `paperLap φ` is continuous (`BOC.continuousOn_lap`), $\rho$ is measurable and satisfies $\mathrm{ofReal}\,m \le \rho(z) \le \mathrm{ofReal}\,M$ everywhere. For any measurable $E \subseteq \mathbb{C}$,
   $$\mu(E) = \int_E \rho\,d\sigma \in \big[\mathrm{ofReal}(m)\,\mathrm{vol}(E),\; \mathrm{ofReal}(M)\,\mathrm{vol}(E)\big].$$
3. `locallyFinite`: Every ball $D(z, 1)$ has $\mu(D(z, 1)) \le \mathrm{ofReal}(M)\cdot \pi < \infty$.
4. `laplacian_eq`: For any $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$, since $0 < m \le \mathrm{paperLap}\,\varphi(z) \le M$, we have $(\rho(z)).\mathrm{toReal} = \mathrm{paperLap}\,\varphi(z)$. Hence by `integral_withDensity_eq_integral_toReal_smul` and `BOC.integral_mul_lap`:
   $$\int \chi\,d\mu = \int \chi(z)\,\mathrm{paperLap}\,\varphi(z)\,d\sigma(z) = \int \mathrm{paperLap}\,\chi(z)\,\varphi(z)\,d\sigma(z) = \int \varphi(z)\,\mathrm{paperLap}\,\chi(z)\,d\sigma(z). \quad\square$$

**Proof of `isBoundedLapWeight_quadratic`.**
Apply `isBoundedLapWeight_of_contDiff` to $\varphi(z) = \alpha |z|^2 \in C^\infty(\mathbb{C})$. By `BOC.lap_const_mul_normSq`, $\mathrm{paperLap}\,\varphi(z) = \alpha$ everywhere, so `volume.withDensity (fun _ ↦ ENNReal.ofReal α) = ENNReal.ofReal α • volume`. $\square$

**Proof of `isBoundedLapWeight_add_quadratic`.**
Let $\varphi_1(z) = \varepsilon |z|^2$ and $\mu_1 = \mathrm{ofReal}(\varepsilon)\cdot\mathrm{vol}$. Note that `IsSubharmonicWeight φ₁ μ₁` holds even when $\varepsilon = 0$ (both sides of `laplacian_eq` vanish) and for $\varepsilon > 0$ by `isBoundedLapWeight_quadratic`. For any $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$, both $\varphi\,\Delta\chi$ and $\varphi_1\,\Delta\chi$ are continuous with compact support (hence integrable), and $\chi$ is bounded with compact support (hence integrable against both locally finite measures $\mu$ and $\mu_1$). Thus
$$\int (\varphi + \varphi_1)\,\Delta\chi = \int \varphi\,\Delta\chi + \int \varphi_1\,\Delta\chi = \int \chi\,d\mu + \int \chi\,d\mu_1 = \int \chi\,d(\mu + \mu_1).$$
Finally $0 < m + \varepsilon \le M + \varepsilon$, and for measurable $E$,
$$(\mathrm{ofReal}(m + \varepsilon))\,\mathrm{vol}(E) = \mathrm{ofReal}(m)\,\mathrm{vol}(E) + \mathrm{ofReal}(\varepsilon)\,\mathrm{vol}(E) \le (\mu + \mu_1)(E) \le \mathrm{ofReal}(M + \varepsilon)\,\mathrm{vol}(E). \quad\square$$

**Proof of `exists_isBoundedLapWeight_sub_quadratic`.**
1. **Radon–Nikodym density:** From `hφ.measure_le`, whenever $\mathrm{vol}(E) = 0$ we have $\mu(E) \le \mathrm{ofReal}(M)\cdot 0 = 0$, so $\mu \ll \mathrm{vol}$. Since $\mu$ and $\mathrm{vol}$ are $\sigma$-finite (`SigmaFinite` follows from `IsLocallyFiniteMeasure` on the second-countable space $\mathbb{C}$), the Radon–Nikodym theorem (`Measure.withDensity_rnDeriv_eq`) yields $\mu = \mathrm{vol.withDensity}\,f$ where $f := \frac{d\mu}{d\mathrm{vol}} : \mathbb{C} \to \mathbb{R}_{\ge 0}^\infty$ is measurable.
2. **A.e. bounds $m \le f \le M$:** Let $A_n := \{z \in D(0, n) : f(z) < \mathrm{ofReal}(m)\}$. If $\mathrm{vol}(A_n) > 0$, then integrating $f < \mathrm{ofReal}(m)$ over $A_n$ gives $\mu(A_n) = \int_{A_n} f\,d\sigma < \mathrm{ofReal}(m)\,\mathrm{vol}(A_n)$, contradicting `hφ.measure_ge`. Hence $\mathrm{vol}(\bigcup_n A_n) = 0$, so $\mathrm{ofReal}(m) \le f$ a.e. Similarly, testing on $\{z \in D(0, n) : f(z) > \mathrm{ofReal}(M)\}$ shows $f \le \mathrm{ofReal}(M)$ a.e.
3. **Constructing $\nu$:** Define $\nu := \mathrm{vol.withDensity}\,(z \mapsto f(z) - \mathrm{ofReal}(\varepsilon))$ (truncated subtraction in $\mathbb{R}_{\ge 0}^\infty$). Because $\mathrm{ofReal}(\varepsilon) \le \mathrm{ofReal}(m) \le f(z) \le \mathrm{ofReal}(M)$ a.e., we have a.e.:
   $$(f(z) - \mathrm{ofReal}(\varepsilon)) + \mathrm{ofReal}(\varepsilon) = f(z), \qquad \mathrm{ofReal}(m - \varepsilon) \le f(z) - \mathrm{ofReal}(\varepsilon) \le \mathrm{ofReal}(M - \varepsilon).$$
   Integrating over any measurable set $E$ gives $\nu(E) + \mathrm{ofReal}(\varepsilon)\,\mathrm{vol}(E) = \mu(E)$, so $\mu = \nu + \mathrm{ofReal}(\varepsilon)\cdot\mathrm{vol}$, and $\mathrm{ofReal}(m - \varepsilon)\,\mathrm{vol}(E) \le \nu(E) \le \mathrm{ofReal}(M - \varepsilon)\,\mathrm{vol}(E)$.
4. **Distributional Laplacian:** Since $0 < m - \varepsilon \le M - \varepsilon$, $\nu$ is locally finite. For every $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$, $\chi$ is integrable with respect to $\nu$ and $\mathrm{ofReal}(\varepsilon)\cdot\mathrm{vol}$, so $\int \chi\,d\mu = \int \chi\,d\nu + \int \chi\,d(\mathrm{ofReal}(\varepsilon)\cdot\mathrm{vol})$. Subtracting $\int \varepsilon|z|^2\,\Delta\chi(z)\,d\sigma = \int \chi\,d(\mathrm{ofReal}(\varepsilon)\cdot\mathrm{vol})$ from `hφ.subharmonic.laplacian_eq` gives $\int (\varphi(z) - \varepsilon|z|^2)\,\Delta\chi(z)\,d\sigma = \int \chi\,d\nu$. $\square$

---

### 2.3 Exact radial potential calculus, smooth mollification, and Riesz–Jensen

Before proving `exists_smooth_mollification`, `riesz_jensen`, and `general_weight_reduction`, we establish the master radial potential identity that powers all three.

#### Master Lemma (Two-kernel radial potential identity)

Let $\eta_1, \eta_2 \in C^\infty_c(\mathbb{C}, \mathbb{R})$ be two smooth, nonnegative, radial probability kernels supported in $D(0, R)$ ($R > 0$), written as $\eta_i(z) = p_i(|z|^2) / \pi$ where each $p_i$ satisfies `BOC.IsProfile p_i (R^2)` (so $p_i \in C^\infty$, $p_i \ge 0$, $p_i(t) = 0$ for $t \ge R^2$, $p_i$ is constant near $0$, and $\int_0^{R^2} p_i(t)\,dt = 1$). Define the cumulative radial mass functions for $t \ge 0$:
$$M_i(t) := \int_{D(0, t)} \eta_i\,d\sigma = 2\pi \int_0^t \frac{p_i(s^2)}{\pi}\,s\,ds = \int_0^{t^2} p_i(\tau)\,d\tau = \mathrm{BOC.massFn}\,p_i\,(t^2).$$
Note that $M_i(0) = 0$, $M_i(t) = 1$ for $t \ge R$, and $M_i'(t) = 2\pi t\,\eta_i(t)$.

Define the radial potential $V : [0, \infty) \to \mathbb{R}$ by
$$V(r) := \frac{1}{2\pi} \int_r^R \frac{M_1(t) - M_2(t)}{t}\,dt,$$
and set $\chi(z) := 4 V(|z|) = \frac{2}{\pi} \int_{|z|}^R \frac{M_1(t) - M_2(t)}{t}\,dt$.

**Claims:**
1. **Identification with `BOC.sFn`:** For every $z \in \mathbb{C}$,
   $$\chi(z) = \frac{1}{\pi}\big(\mathrm{BOC.sFn}\,p_1\,(R^2)\,(|z|^2) - \mathrm{BOC.sFn}\,p_2\,(R^2)\,(|z|^2)\big).$$
   *Proof:* By definition (`BOC.sFn`), $\mathrm{sFn}\,p_i\,(R^2)\,(r^2) = -\log(R^2) + \int_{r^2}^{R^2} g_{p_i}(\tau)\,d\tau$ where $g_{p_i}(\tau) = \mathrm{massFn}\,p_i(\tau) / \tau$ for $\tau > 0$ (`BOC.gFn_eq_inv_mul_massFn`). For $r > 0$, substituting $\tau = t^2$ ($d\tau / \tau = 2\,dt/t$) yields
   $$\int_{r^2}^{R^2} g_{p_i}(\tau)\,d\tau = 2 \int_r^R \frac{\mathrm{massFn}\,p_i(t^2)}{t}\,dt = 2 \int_r^R \frac{M_i(t)}{t}\,dt.$$
   Subtracting $i = 2$ from $i = 1$ cancels $-\log(R^2)$, giving $\frac{1}{\pi}(s_{p_1}(r^2) - s_{p_2}(r^2)) = \frac{2}{\pi}\int_r^R \frac{M_1(t) - M_2(t)}{t}\,dt = 4 V(r)$. By continuity at $r = 0$ (since $p_i$ is constant near $0$, $M_i(t) = c_i t^2$ near $0$, so $(M_1(t) - M_2(t))/t$ is smooth at $t = 0$), equality holds at $z = 0$ as well.
2. **Smoothness and compact support:** By `BOC.IsProfile.contDiff_sFn` and `BOC.IsProfile.sFn_of_ge`, $\chi \in C^\infty(\mathbb{C})$ and $\chi(z) = 0$ for all $|z| \ge R$ (since $s_{p_1}(|z|^2) = -\log|z|^2 = s_{p_2}(|z|^2)$ for $|z|^2 \ge R^2$).
3. **Exact Laplacian:** By `BOC.IsProfile.lap_sFn_normSq`,
   $$\Delta_{\mathrm{paper}} \chi(z) = \frac{1}{\pi}\big(-p_1(|z|^2) - (-p_2(|z|^2))\big) = \eta_2(z) - \eta_1(z)$$
   (equivalently, $\Delta_{\mathrm{std}} V(|z|) = \eta_2(z) - \eta_1(z)$).
4. **Difference formula for any `IsSubharmonicWeight φ μ`:** For every $z \in \mathbb{C}$, applying `hφ.laplacian_eq` to the smooth compactly supported test function $w \mapsto \chi(w - z)$ (using translation invariance `BOC.lap_comp_sub` and radial symmetry $\eta_i(w - z) = \eta_i(z - w)$) gives
   $$(\varphi * \eta_2)(z) - (\varphi * \eta_1)(z) = \int_{\mathbb{C}} \varphi(w)\big(\eta_2(w - z) - \eta_1(w - z)\big)\,d\sigma(w) = \int_{\mathbb{C}} \chi(w - z)\,d\mu(w).$$
   Moreover, if $M_1(t) \ge M_2(t)$ for all $t \in [0, R]$ (so $\chi \ge 0$), Tonelli's theorem gives
   $$(\varphi * \eta_2)(z) - (\varphi * \eta_1)(z) = \frac{2}{\pi} \int_{\mathbb{C}} \left(\int_0^R \mathbf{1}_{\{|w - z| < t\}} \frac{M_1(t) - M_2(t)}{t}\,dt\right) d\mu(w) = \frac{2}{\pi} \int_0^R \frac{M_1(t) - M_2(t)}{t}\,\mu(D(z, t))\,dt.$$
   (Here replacing $\{|w - z| \le t\}$ by $\{|w - z| < t\}$ does not change the inner Lebesgue integral in $t$ because $\{t = |w - z|\}$ is a single point of Lebesgue measure $0$ for each fixed $w$!)
5. **Integral of $\chi$ against Lebesgue measure:** When $M_1 \ge M_2$, specializing $\mu = \mathrm{vol}$ ($\mu(D(z, t)) = \pi t^2$) yields
   $$\int_{\mathbb{C}} \chi(u)\,d\sigma(u) = \frac{2}{\pi} \int_0^R \frac{M_1(t) - M_2(t)}{t}\cdot \pi t^2\,dt = 2 \int_0^R t\big(M_1(t) - M_2(t)\big)\,dt \le 2 \int_0^R t\,dt = R^2.$$

---

#### Theorem `exists_smooth_mollification`

```lean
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
          upperDensity μ Γ)
```

**Detailed proof.**
Set $a := (\delta/2)^2$, $b := \delta^2$ ($0 < a < b$), and let $\eta_\delta := \mathrm{BOC.kernel}\,a\,b \in C^\infty_c(\mathbb{C})$. By `BerndtssonOrtegaCerda.Potential.Radial`, $\eta_\delta \ge 0$, $\eta_\delta(u) = 0$ for $|u| \ge \delta$, $\int \eta_\delta\,d\sigma = 1$, and $\eta_\delta$ is radial ($\eta_\delta(-u) = \eta_\delta(u)$). Define
$$\psi(z) := (\varphi * \eta_\delta)(z) = \int_{\mathbb{C}} \varphi(w)\,\eta_\delta(z - w)\,d\sigma(w).$$

1. **Smoothness (`ContDiff ℝ ⊤ ψ`):** Since $\varphi$ is continuous (hence locally integrable) and $\eta_\delta \in C^\infty_c(\mathbb{C})$, Mathlib's `HasCompactSupport.contDiff_convolution_right` (for bilinear multiplication `ℝ × ℝ → ℝ`) gives `ContDiff ℝ ⊤ ψ`.
2. **Exact formula and bounds for $\Delta\psi$:** Differentiating twice under the integral sign (justified by `HasCompactSupport.hasFDerivAt_convolution_right` applied twice, since $\eta_\delta \in C^\infty_c(\mathbb{C})$), we obtain for every $z \in \mathbb{C}$:
   $$\mathrm{paperLap}\,\psi(z) = \int_{\mathbb{C}} \varphi(w)\,(\mathrm{paperLap}\,\eta_\delta)(z - w)\,d\sigma(w).$$
   Because $\eta_\delta$ is radial, $\eta_\delta(z - w) = \eta_\delta(w - z)$, so $(\mathrm{paperLap}\,\eta_\delta)(z - w) = \mathrm{paperLap}(w \mapsto \eta_\delta(w - z))(w)$ (`BOC.lap_comp_sub`). Applying `hφ.subharmonic.laplacian_eq` to the test function $w \mapsto \eta_\delta(w - z)$ gives
   $$\mathrm{paperLap}\,\psi(z) = \int_{\mathbb{C}} \eta_\delta(w - z)\,d\mu(w) = \int_{\mathbb{C}} \eta_\delta(z - w)\,d\mu(w).$$
   Since $\eta_\delta \ge 0$ and $m\,\mathrm{vol} \le \mu \le M\,\mathrm{vol}$ (integrating $\eta_\delta(z - \cdot)$ against $m\,\mathrm{vol} \le \mu \le M\,\mathrm{vol}$),
   $$m = m \int_{\mathbb{C}} \eta_\delta(z - w)\,d\sigma(w) \le \mathrm{paperLap}\,\psi(z) \le M \int_{\mathbb{C}} \eta_\delta(z - w)\,d\sigma(w) = M.$$
3. **Uniform Lipschitz bound for $\Delta\psi$ (N-02 item 2):** Since $\eta_\delta \in C^\infty_c(\mathbb{C})$, $\nabla\eta_\delta$ is continuous with compact support in $\overline{D(0, \delta)}$, so $L_0 := \int_{\mathbb{C}} \|\mathrm{fderiv}\,\mathbb{R}\,\eta_\delta(u)\|\,d\sigma(u) < \infty$. For any $z, w \in \mathbb{C}$, by the fundamental theorem of calculus along the segment $t \mapsto (1 - t)w + t z$ ($t \in [0, 1]$),
   $$|\eta_\delta(z - \zeta) - \eta_\delta(w - \zeta)| \le |z - w| \int_0^1 \|\mathrm{fderiv}\,\mathbb{R}\,\eta_\delta((1 - t)w + t z - \zeta)\|\,dt.$$
   Integrating against $\mu \le M\,\mathrm{vol}$ and applying Tonelli + translation invariance of Lebesgue measure gives
   $$|\mathrm{paperLap}\,\psi(z) - \mathrm{paperLap}\,\psi(w)| \le M \int_{\mathbb{C}} |\eta_\delta(z - \zeta) - \eta_\delta(w - \zeta)|\,d\sigma(\zeta) \le (M L_0)\,|z - w|.$$
4. **Sharp perturbation bound $0 \le \psi(z) - \varphi(z) \le M\delta^2$:** Fix $z \in \mathbb{C}$. For any $0 < \varepsilon < \delta / 2$, let $\eta_\varepsilon := \mathrm{BOC.kernel}\,((\varepsilon/2)^2)\,(\varepsilon^2)$. Because $\varepsilon^2 \le (\delta/2)^2 = a$, the radial mass functions satisfy $M_\varepsilon(t) = 1 \ge M_\delta(t)$ for $t \ge \varepsilon$, and on $[0, \varepsilon]$ both `BOC.sFun_le_sFun` and the Master Lemma apply directly (with $p_1 = \mathrm{planeProfile}((\varepsilon/2)^2, \varepsilon^2)$, $p_2 = \mathrm{planeProfile}(a, b)$, $R = \delta$). Indeed, by `BOC.sFun_le_sFun`, $\chi_{\varepsilon,\delta}(u) := \frac{1}{\pi}(s_{\eta_\varepsilon}(|u|^2) - s_{\eta_\delta}(|u|^2)) \ge 0$ everywhere! Thus the Master Lemma gives
   $$0 \le (\varphi * \eta_\delta)(z) - (\varphi * \eta_\varepsilon)(z) = \int_{\mathbb{C}} \chi_{\varepsilon,\delta}(w - z)\,d\mu(w) \le M \int_{\mathbb{C}} \chi_{\varepsilon,\delta}(u)\,d\sigma(u) = 2M \int_0^\delta t\big(M_\varepsilon(t) - M_\delta(t)\big)\,dt \le 2M \int_0^\delta t\,dt = M\delta^2.$$
   (Even more directly, without needing $M_\varepsilon \ge M_\delta$ pointwise, we already have $\chi_{\varepsilon,\delta} \ge 0$ from `BOC.sFun_le_sFun`, and $\int_{\mathbb{C}} \chi_{\varepsilon,\delta}\,d\sigma = (\mathrm{normSq} * \eta_\delta)(0) - (\mathrm{normSq} * \eta_\varepsilon)(0) \le \delta^2$ since $\mathrm{paperLap}(|u|^2) = 1$ and $\eta_\delta$ is supported in $D(0, \delta)$!)
   Now let $\varepsilon \to 0^+$. Because $\varphi$ is continuous at $z$, for every $\tau > 0$ there is $\varepsilon_0 > 0$ such that $|\varphi(w) - \varphi(z)| < \tau$ on $D(z, \varepsilon_0)$, whence $|(\varphi * \eta_\varepsilon)(z) - \varphi(z)| \le \int_{D(z, \varepsilon)} |\varphi(w) - \varphi(z)| \eta_\varepsilon(z - w)\,d\sigma(w) \le \tau$ for $\varepsilon < \varepsilon_0$. Thus $(\varphi * \eta_\varepsilon)(z) \to \varphi(z)$, and passing to the limit in $0 \le \psi(z) - (\varphi * \eta_\varepsilon)(z) \le M\delta^2$ yields
   $$0 \le \psi(z) - \varphi(z) \le M\delta^2.$$
5. **`BOC.GoodWeight (fun z ↦ 2 * ψ z)`:** Since $\psi \in C^\infty$, $2\psi \in C^2$. By `BOC.lap_const_mul`, $\mathrm{BOC.lap}(2\psi)(z) = 2\,\mathrm{paperLap}\,\psi(z) \in [2m, 2M]$, giving `lap_nonneg` ($2m > 0$) and `lap_bdd` (with upper bound $2M$).
6. **Unchanged uniform densities $D^\pm$:** Let $\nu := \mathrm{vol.withDensity}\,(z \mapsto \mathrm{ofReal}(\mathrm{paperLap}\,\psi(z)))$. For any measurable $E \subseteq \mathbb{C}$, Tonelli's theorem on $\mathrm{paperLap}\,\psi(z) = \int \eta_\delta(z - w)\,d\mu(w)$ yields
   $$\nu(E) = \int_E \left(\int_{\mathbb{C}} \eta_\delta(z - w)\,d\mu(w)\right) d\sigma(z) = \int_{\mathbb{C}} \eta_\delta(u)\,\mu(E - u)\,d\sigma(u).$$
   For $E = D(z, r)$ with $r > \delta$ and $|u| < \delta$, we have $D(z, r - \delta) \subseteq D(z - u, r) \subseteq D(z, r + \delta)$, so integrating against $\eta_\delta \ge 0$ (mass $1$) gives
   $$\mu(D(z, r - \delta)) \le \nu(D(z, r)) \le \mu(D(z, r + \delta)).$$
   Using `hφ.measure_ge` and `hφ.measure_le`, the annulus $A = D(z, r + \delta) \setminus D(z, r - \delta)$ has area $\pi((r + \delta)^2 - (r - \delta)^2) = 4\pi \delta r$, so
   $$\mu(D(z, r + \delta)) - \mu(D(z, r - \delta)) = \mu(A) \le 4\pi M \delta r, \qquad \mu(D(z, r - \delta)) \ge \pi m (r - \delta)^2.$$
   Setting $\alpha(r) := \frac{4 M \delta r}{m (r - \delta)^2} \to 0$ as $r \to \infty$, we have uniformly for ALL $z \in \mathbb{C}$ and $r > \delta$:
   $$(1 + \alpha(r))^{-1}\,\mu(D(z, r)) \le \mu(D(z, r - \delta)) \le \nu(D(z, r)) \le \mu(D(z, r + \delta)) \le (1 + \alpha(r))\,\mu(D(z, r)).$$
   Since $0 < \mu(D(z, r)), \nu(D(z, r)) < \infty$, dividing `((Γ ∩ ball z r).encard : ℝ≥0∞)` by $\nu(D(z, r))$ vs $\mu(D(z, r))$ yields, for every $\Gamma \subseteq \mathbb{C}$, every $z \in \mathbb{C}$, and every $r > \delta$:
   $$(1 + \alpha(r))^{-1}\,\mathrm{densityQuot}\,\mu\,\Gamma\,r\,z \le \mathrm{densityQuot}\,\nu\,\Gamma\,r\,z \le (1 + \alpha(r))\,\mathrm{densityQuot}\,\mu\,\Gamma\,r\,z.$$
   Taking $\inf_z$ (resp. $\sup_z$) preserves both inequalities (multiplying by a finite positive constant commutes with `⨅` and `⨆` in $\mathbb{R}_{\ge 0}^\infty$). For any fixed $\lambda > 1$, eventually $1 + \alpha(r) \le \lambda$, so $\lambda^{-1} D^-_\mu(\Gamma) \le D^-_\nu(\Gamma) \le \lambda D^-_\mu(\Gamma)$ (and identically for $D^+$). Letting $\lambda \downarrow 1$ gives $D^-_\nu(\Gamma) = D^-_\mu(\Gamma)$ and $D^+_\nu(\Gamma) = D^+_\mu(\Gamma)$. $\square$

---

#### Theorem `riesz_jensen`

```lean
theorem riesz_jensen {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    Real.circleAverage φ z R - φ z =
      (2 / Real.pi) * ∫ s in Ioo 0 R, (μ (ball z s)).toReal / s
```

**Detailed proof.**
Fix $z \in \mathbb{C}$ and $R > 0$. For $0 < \varepsilon < R / 4$, construct two smooth radial profiles in `BOC.IsProfile · (R^2)`:
1. **Inner mollifier:** $p_{1, \varepsilon} := \mathrm{BOC.planeProfile}\,((\varepsilon/2)^2)\,(\varepsilon^2)$, with radial kernel $\eta_{1, \varepsilon}(u) = p_{1, \varepsilon}(|u|^2)/\pi$ supported in $D(0, \varepsilon)$ and cumulative mass $M_\varepsilon(t) = \int_0^{t^2} p_{1, \varepsilon}(\tau)\,d\tau$ (satisfying $M_\varepsilon(t) = 1$ for $t \ge \varepsilon$ and $0 \le M_\varepsilon(t) \le 1$).
2. **Outer annular mollifier:** Pick a smooth nonnegative bump $\beta_\varepsilon \in C^\infty(\mathbb{R})$ supported in $((R - \varepsilon)^2, R^2)$ with $\int_{(R-\varepsilon)^2}^{R^2} \beta_\varepsilon(\tau)\,d\tau = 1$ (for instance, normalized `Real.smoothTransition` product on the interval $((R-\varepsilon)^2, R^2)$). Because $\beta_\varepsilon(\tau) = 0$ for all $\tau \le (R - \varepsilon)^2$ (and $(R - \varepsilon)^2 > 0$), $\beta_\varepsilon$ is constant ($= 0$) near $0$, so `BOC.IsProfile β_ε (R^2)` holds! Set $\eta_{2, \varepsilon}(u) := \beta_\varepsilon(|u|^2) / \pi$ and $N_\varepsilon(t) := \int_0^{t^2} \beta_\varepsilon(\tau)\,d\tau$ (so $N_\varepsilon(t) = 0$ for $t \le R - \varepsilon$, $0 \le N_\varepsilon(t) \le 1$, and $N_\varepsilon(t) = 1$ for $t \ge R$).

Since $\varepsilon < R / 4 < R - \varepsilon$, we have $M_\varepsilon(t) \ge N_\varepsilon(t)$ for ALL $t \in [0, R]$:
- for $t \le R - \varepsilon$: $N_\varepsilon(t) = 0 \le M_\varepsilon(t)$;
- for $t > R - \varepsilon > \varepsilon$: $M_\varepsilon(t) = 1 \ge N_\varepsilon(t)$.

Applying the Master Lemma with $V_\varepsilon(r) = \frac{1}{2\pi} \int_r^R \frac{M_\varepsilon(t) - N_\varepsilon(t)}{t}\,dt$ and $\chi_\varepsilon = 4 V_\varepsilon$ gives:
$$(\varphi * \eta_{2, \varepsilon})(z) - (\varphi * \eta_{1, \varepsilon})(z) = \frac{2}{\pi} \int_0^R \frac{M_\varepsilon(t) - N_\varepsilon(t)}{t}\,\big(\mu(D(z, t))\big).\mathrm{toReal}\,dt.$$

Now pass to the limit along the sequence $\varepsilon_n := R / (5(n + 1)) \to 0^+$ (using $\varepsilon_n \in (0, R/4)$ so Mathlib's sequential `tendsto_integral_of_dominated_convergence` applies directly):
1. **First term on LHS:** Using `BOC.integral_eq_integral_circleAverage` centered at $z$,
   $$(\varphi * \eta_{2, \varepsilon})(z) = \int_0^\infty (2\pi s)\,\frac{\beta_\varepsilon(s^2)}{\pi}\,\mathrm{circleAverage}\,\varphi\,z\,s\,ds = \int_{R - \varepsilon}^R 2s\,\beta_\varepsilon(s^2)\,\mathrm{circleAverage}\,\varphi\,z\,s\,ds.$$
   Because $\int_{R - \varepsilon}^R 2s\,\beta_\varepsilon(s^2)\,ds = \int_{(R-\varepsilon)^2}^{R^2} \beta_\varepsilon(\tau)\,d\tau = 1$ and $2s\,\beta_\varepsilon(s^2) \ge 0$,
   $$\big|(\varphi * \eta_{2, \varepsilon})(z) - \mathrm{circleAverage}\,\varphi\,z\,R\big| \le \sup_{s \in [R - \varepsilon, R]} \big|\mathrm{circleAverage}\,\varphi\,z\,s - \mathrm{circleAverage}\,\varphi\,z\,R\big|.$$
   Since $\varphi$ is uniformly continuous on the compact disc $\overline{D(z, R)}$, $s \mapsto \mathrm{circleAverage}\,\varphi\,z\,s$ is continuous at $s = R$, so $(\varphi * \eta_{2, \varepsilon})(z) \to \mathrm{circleAverage}\,\varphi\,z\,R$.
2. **Second term on LHS:** By continuity of $\varphi$ at $z$, $(\varphi * \eta_{1, \varepsilon})(z) \to \varphi(z)$.
3. **RHS:** For every fixed $t \in (0, R)$, once $\varepsilon < \min(t, R - t)$ we have $M_\varepsilon(t) = 1$ and $N_\varepsilon(t) = 0$, so $M_\varepsilon(t) - N_\varepsilon(t) \to 1$ pointwise on $(0, R)$. Furthermore,
   $$0 \le \frac{M_\varepsilon(t) - N_\varepsilon(t)}{t}\,(\mu(D(z, t))).\mathrm{toReal} \le \frac{M \pi t^2}{t} = M \pi t \in L^1(0, R).$$
   By the Dominated Convergence Theorem (`tendsto_integral_of_dominated_convergence`), the RHS converges to $\frac{2}{\pi} \int_{(0, R)} \frac{(\mu(D(z, t))).\mathrm{toReal}}{t}\,dt$.

Equating limits completes the proof. $\square$

---

### 2.4 Transfer under bounded weight perturbations

```lean
theorem fockNorm_le_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm φ₁ p f ≤ ENNReal.ofReal (Real.exp C) * fockNorm φ₂ p f

theorem memFock_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock φ₁ p f ↔ MemFock φ₂ p f

theorem memFockZero_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (f : ℂ → ℂ) :
    MemFockZero φ₁ f ↔ MemFockZero φ₂ f

theorem seqNorm_le_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) (a : ℂ → ℂ) :
    seqNorm φ₁ p Γ a ≤ ENNReal.ofReal (Real.exp C) * seqNorm φ₂ p Γ a

theorem isSampling_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsSampling φ₁ p Γ ↔ IsSampling φ₂ p Γ

theorem isSamplingZero_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (Γ : Set ℂ) :
    IsSamplingZero φ₁ Γ ↔ IsSamplingZero φ₂ Γ

theorem isInterpolating_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsInterpolating φ₁ p Γ ↔ IsInterpolating φ₂ p Γ

theorem isUniquenessSet_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsUniquenessSet φ₁ p Γ ↔ IsUniquenessSet φ₂ p Γ
```

**Detailed proof.**
Note first that evaluating `hC 0` gives $0 \le |\varphi_1(0) - \varphi_2(0)| \le C$, so $e^C \ge 1$ and $\mathrm{ofReal}(e^C) > 0$. For every $z \in \mathbb{C}$, $-\varphi_1(z) \le C - \varphi_2(z)$, hence
$$e^{-\varphi_1(z)} \le e^C e^{-\varphi_2(z)}, \qquad \|g(z)\| e^{-\varphi_1(z)} \le e^C \big(\|g(z)\| e^{-\varphi_2(z)}\big).$$
By symmetry (`|φ₂ z - φ₁ z| = |φ₁ z - φ₂ z| ≤ C`), the reverse inequality also holds.

1. **`fockNorm_le_of_abs_sub_le` (and measurability-free `p = ∞` case):**
   - If $p = \infty$: take `⨆ z` using `ENNReal.mul_iSup` (no measurability hypotheses needed!).
   - If $p \ne \infty$: under Mathlib `v4.36.0`, `eLpNorm g p volume` returns $\infty$ whenever `g` is not `AEStronglyMeasurable`. Split via `by_cases h2 : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ₂ z) : ℂ)) volume`:
     - If `¬ h2`: then `fockNorm φ₂ p f = ∞` (`eLpNorm_of_not_aestronglyMeasurable`), so the RHS equals $\mathrm{ofReal}(e^C)\cdot\infty = \infty$ (since $e^C > 0$), and `LHS ≤ ∞` holds trivially.
     - If `h2`: since `hφ₁, hφ₂` are measurable, `z ↦ (Real.exp (φ₂ z - φ₁ z) : ℂ)` is measurable (hence `AEStronglyMeasurable`), so `z ↦ f z * (Real.exp (-φ₁ z) : ℂ) = (f z * Real.exp (-φ₂ z)) * Real.exp (φ₂ z - φ₁ z)` is ALSO `AEStronglyMeasurable`. Now:
       - If $p = 0$: both sides equal $0$ (`eLpNorm_exponent_zero`).
       - If $0 < p < \infty$: pointwise `‖f z * exp(-φ₁ z)‖ₑ ≤ ‖(Real.exp C : ℝ) • (f z * exp(-φ₂ z))‖ₑ`, so `eLpNorm_mono_eNorm` and `eLpNorm_const_smul` give `fockNorm φ₁ p f ≤ ofReal(exp C) * fockNorm φ₂ p f`.
2. **`seqNorm_le_of_abs_sub_le`:**
   - If $p = \infty$: take `⨆ γ ∈ Γ` via `ENNReal.mul_iSup`.
   - If $p = 0$: `p.toReal = 0`, so `1 / p.toReal = 0`, and in `ℝ≥0∞` both sides satisfy `seqNorm φ₁ 0 Γ a = 1 ≤ ofReal(exp C) * 1 = ofReal(exp C) * seqNorm φ₂ 0 Γ a` since $e^C \ge 1$.
   - If $0 < p < \infty$: let $q = p.\mathrm{toReal} > 0$. Raising the pointwise inequality to the $q$-th power, summing over $\gamma \in \Gamma$ via `ENNReal.tsum_mul_left`, and raising to the $(1/q)$-th power via `ENNReal.mul_rpow_of_nonneg` and `ENNReal.rpow_rpow_inv` yields `seqNorm φ₁ p Γ a ≤ ofReal(exp C) * seqNorm φ₂ p Γ a`.
3. **`memFock_iff_of_abs_sub_le`:** By `fockNorm_le_of_abs_sub_le` in both directions and `ENNReal.mul_lt_top`, `fockNorm φ₁ p f < ∞ ↔ fockNorm φ₂ p f < ∞`.
4. **`memFockZero_iff_of_abs_sub_le`:** Uses only the measurability-free $p = \infty$ bound `fockNorm φ₁ ∞ f ≤ ofReal(exp C) * fockNorm φ₂ ∞ f` together with the squeeze $0 \le \|f(z)\| e^{-\varphi_1(z)} \le e^C \|f(z)\| e^{-\varphi_2(z)}$ along `cocompact ℂ` (no measurability needed!).
5. **`isSampling_iff_of_abs_sub_le`:** If $\Gamma$ is sampling for $\mathcal{F}^p_{\varphi_1}$ with constant $C_1 > 0$, then for every $f \in \mathcal{F}^p_{\varphi_2} = \mathcal{F}^p_{\varphi_1}$:
   - $\|f\|_{\varphi_2, p} \le e^C \|f\|_{\varphi_1, p} \le e^C C_1 \|f|\Gamma\|_{\varphi_1, p} \le e^{2C} C_1 \|f|\Gamma\|_{\varphi_2, p}$;
   - when $p \ne \infty$: $\|f|\Gamma\|_{\varphi_2, p} \le e^C \|f|\Gamma\|_{\varphi_1, p} \le e^C C_1 \|f\|_{\varphi_1, p} \le e^{2C} C_1 \|f\|_{\varphi_2, p}$.
   Thus $C_2 := \mathrm{Real.toNNReal}(e^{2C}) \cdot C_1 > 0$ witnesses `IsSampling φ₂ p Γ`. By symmetry, the converse holds. (Note: even at $p = 0$, both sides are identically `False` since `f = 0` has `fockNorm = 0` and `seqNorm = 1`, so `False ↔ False` holds.)
6. **`isSamplingZero_iff_of_abs_sub_le`, `isInterpolating_iff_of_abs_sub_le`, `isUniquenessSet_iff_of_abs_sub_le`:** Immediate from `memFock_iff_of_abs_sub_le`, `memFockZero_iff_of_abs_sub_le`, `fockNorm_le_of_abs_sub_le` (measurability-free at $p = \infty$), and `seqNorm_le_of_abs_sub_le`. $\square$

---

### 2.5 Density comparison under quadratic perturbations

```lean
theorem lowerDensity_le_upperDensity (μ : Measure ℂ) (Γ : Set ℂ) :
    lowerDensity μ Γ ≤ upperDensity μ Γ

theorem mul_lowerDensity_add_quadratic_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) (Γ : Set ℂ) :
    ENNReal.ofReal (1 + ε / M) * lowerDensity (μ + ENNReal.ofReal ε • volume) Γ ≤
      lowerDensity μ Γ

theorem lowerDensity_le_mul_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) (Γ : Set ℂ) :
    lowerDensity μ Γ ≤
      ENNReal.ofReal (1 + ε / m) * lowerDensity (μ + ENNReal.ofReal ε • volume) Γ

theorem upperDensity_sub_quadratic_le {φ : ℂ → ℝ} {μ ν : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε0 : 0 ≤ ε) (hεm : ε < m)
    (hμν : μ = ν + ENNReal.ofReal ε • volume) (Γ : Set ℂ) :
    upperDensity ν Γ ≤ ENNReal.ofReal (m / (m - ε)) * upperDensity μ Γ
```

**Detailed proof.**
1. **`lowerDensity_le_upperDensity`:** For every $r \in \mathbb{R}$, $\inf_{z \in \mathbb{C}} \mathrm{densityQuot}\,\mu\,\Gamma\,r\,z \le \mathrm{densityQuot}\,\mu\,\Gamma\,r\,0 \le \sup_{z \in \mathbb{C}} \mathrm{densityQuot}\,\mu\,\Gamma\,r\,z$. Applying `Filter.liminf_le_liminf` followed by `Filter.liminf_le_limsup` (valid since `atTop : Filter ℝ` is `NeBot` and `ℝ≥0∞` is a complete linear order) yields `lowerDensity μ Γ ≤ upperDensity μ Γ`.
2. **Helper on positive scaling in $\mathbb{R}_{\ge 0}^\infty$:** If $c \in (0, \infty)$ is a finite positive constant in $\mathbb{R}_{\ge 0}^\infty$, then multiplication by $c$ is an order isomorphism of $\mathbb{R}_{\ge 0}^\infty$, so it commutes with `⨅`, `⨆`, `liminf`, and `limsup`.
3. **Measure ratio bounds on any ball $B = D(z, r)$ ($r > 0$):** From $0 < m \le M$ and `hφ.measure_ge`, `hφ.measure_le`, we have $0 < \mathrm{ofReal}(m)\,\mathrm{vol}(B) \le \mu(B) \le \mathrm{ofReal}(M)\,\mathrm{vol}(B) < \infty$.
   - For `mul_lowerDensity_add_quadratic_le`: Since $\mathrm{vol}(B) \ge \mathrm{ofReal}(M^{-1})\,\mu(B)$,
     $$(\mu + \mathrm{ofReal}(\varepsilon)\cdot\mathrm{vol})(B) \ge \mathrm{ofReal}(1 + \varepsilon/M)\,\mu(B).$$
     Therefore, for every $z \in \mathbb{C}$ and $r > 0$,
     $$\mathrm{ofReal}(1 + \varepsilon/M)\,\frac{n(z, r)}{(\mu + \varepsilon\,\mathrm{vol})(B)} \le \frac{n(z, r)}{\mu(B)}.$$
     Taking `⨅ z` and `liminf` over $r \to \infty$ (the inequality holds eventually for $r > 0$) gives `ofReal (1 + ε / M) * lowerDensity (μ + ε·vol) Γ ≤ lowerDensity μ Γ`.
   - For `lowerDensity_le_mul_add_quadratic`: Since $\mathrm{vol}(B) \le \mathrm{ofReal}(m^{-1})\,\mu(B)$,
     $$(\mu + \mathrm{ofReal}(\varepsilon)\cdot\mathrm{vol})(B) \le \mathrm{ofReal}(1 + \varepsilon/m)\,\mu(B),$$
     whence $\mathrm{densityQuot}\,\mu\,\Gamma\,r\,z \le \mathrm{ofReal}(1 + \varepsilon/m)\,\mathrm{densityQuot}\,(\mu + \varepsilon\,\mathrm{vol})\,\Gamma\,r\,z$ for all $r > 0, z \in \mathbb{C}$. Take `⨅ z` and `liminf`.
   - For `upperDensity_sub_quadratic_le`: From $\mu(B) = \nu(B) + \mathrm{ofReal}(\varepsilon)\,\mathrm{vol}(B)$ and $\mathrm{ofReal}(\varepsilon)\,\mathrm{vol}(B) \le \mathrm{ofReal}(\varepsilon/m)\,\mu(B)$ (with all quantities finite!), we get
     $$\nu(B) \ge \mathrm{ofReal}\!\left(1 - \frac{\varepsilon}{m}\right)\mu(B) = \mathrm{ofReal}\!\left(\frac{m - \varepsilon}{m}\right)\mu(B) > 0.$$
     Dividing $n(z, r)$ by both sides gives $\mathrm{densityQuot}\,\nu\,\Gamma\,r\,z \le \mathrm{ofReal}\big(\frac{m}{m - \varepsilon}\big)\,\mathrm{densityQuot}\,\mu\,\Gamma\,r\,z$ for all $r > 0, z \in \mathbb{C}$. Taking `⨆ z` and `limsup` concludes the proof. $\square$

---

### 2.6 Section 2 remark: reduction of general weights (pp. 249–250, N-02)

```lean
theorem general_weight_reduction {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsGenSubharmonicWeight φ μ) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (m M C : ℝ),
      IsBoundedLapWeight ψ ν m M ∧
      (∀ z, |φ z - ψ z| ≤ C) ∧
      ∀ Γ : Set ℂ, lowerDensity ν Γ = lowerDensity μ Γ ∧ upperDensity ν Γ = upperDensity μ Γ
```

**Detailed proof.**
Unpack `hφ`: we have `hsub : IsSubharmonicWeight φ μ`, radii/constants $R > 0, c > 0$ with $\mu(D(z, R)) \ge c$ for all $z \in \mathbb{C}$, and $C_0' \in \mathbb{R}$ such that, setting $C_0 := \max(C_0', 0) \ge 0$ (which satisfies `ENNReal.ofReal C₀' = ENNReal.ofReal C₀`, and in fact $C_0 > 0$ follows from `pos_ball`),
$$\int_{D(z, 1)} \Big(\text{if } \zeta = z \text{ then } \infty \text{ else } \log\frac{1}{|z - \zeta|}\Big)\,d\mu(\zeta) \le C_0 \qquad \forall z \in \mathbb{C}.$$

**Step 1: Uniform upper bound on $\mu(D(z, r))$ and finiteness of the logarithmic integral.**
1. For every $z \in \mathbb{C}$, $\mu(\{z\}) = 0$: if $\mu(\{z\}) > 0$, then the integrand equals $\infty$ on $\{z\}$, giving $\infty \le C_0$, contradiction.
2. For every $\zeta \in D(z, 1/2) \setminus \{z\}$, $\log(|z - \zeta|^{-1}) \ge \log 2 > 0$. Thus
   $$(\log 2)\,\mu(D(z, 1/2)) \le \int_{D(z, 1)} \log\frac{1}{|z - \zeta|}\,d\mu(\zeta) \le C_0 \implies \mu(D(z, 1/2)) \le \frac{C_0}{\log 2} =: A_0 \quad \forall z \in \mathbb{C}.$$
3. For any radius $\rho > 0$, cover $D(0, \rho)$ by finitely many open balls $D(x_1, 1/2), \dots, D(x_K, 1/2)$ (by compactness of $\overline{D(0, \rho)}$). Translating by $z$ gives $D(z, \rho) \subseteq \bigcup_{i=1}^K D(z + x_i, 1/2)$, so
   $$\mu(D(z, \rho)) \le K(\rho)\,A_0 < \infty \qquad \forall z \in \mathbb{C}.$$
4. For any $\rho > 0$ and any $z \in \mathbb{C}$, Tonelli's theorem (using $\mu(\{z\}) = 0$ so $|z - \zeta| > 0$ for $\mu$-a.e. $\zeta$) gives
   $$\int_0^\rho \frac{(\mu(D(z, t))).\mathrm{toReal}}{t}\,dt = \int_{D(z, \rho)} \left(\int_{|z - \zeta|}^\rho \frac{dt}{t}\right) d\mu(\zeta) = \int_{D(z, \rho)} \log\frac{\rho}{|z - \zeta|}\,d\mu(\zeta).$$
   Split $D(z, \rho)$ into $D(z, \rho) \cap D(z, 1)$ (where $\log\frac{\rho}{|z - \zeta|} = \log\rho + \log\frac{1}{|z - \zeta|} \le \max(\log\rho, 0) + \log\frac{1}{|z - \zeta|}$) and $D(z, \rho) \setminus D(z, 1)$ (where $|z - \zeta| \ge 1$, so $\log\frac{\rho}{|z - \zeta|} \le \max(\log\rho, 0)$). Hence
   $$\int_0^\rho \frac{(\mu(D(z, t))).\mathrm{toReal}}{t}\,dt \le C_0 + \max(\log\rho, 0)\,K(\rho)\,A_0 =: B(\rho) < \infty \qquad \forall z \in \mathbb{C}.$$

**Step 2: Smooth radial regularization $\psi = \varphi * \rho$.**
(In the paper's §2 remark, $\psi$ is the raw disc average $\frac{1}{\pi R^2}\int_{D(z, R)} \varphi\,d\sigma$. Using a smooth radial bump $\rho$ supported in $D(0, 2R)$ and bounded below on $D(0, R)$ gives an even smoother $\psi \in C^\infty(\mathbb{C})$ and integrates directly with `BOC.Potential.Radial`!)

Let $\rho := \mathrm{BOC.kernel}\,(R^2)\,(4 R^2) \in C^\infty_c(\mathbb{C})$ and define $\psi := \varphi * \rho \in C^\infty(\mathbb{C})$, with measure $\nu := \mathrm{vol.withDensity}\,(z \mapsto \mathrm{ofReal}(\mathrm{paperLap}\,\psi(z)))$.
1. As in Step 2 of `exists_smooth_mollification`, $\mathrm{paperLap}\,\psi(z) = \int_{\mathbb{C}} \rho(z - w)\,d\mu(w)$.
2. By `BOC.indicator_le_kernel` and `BOC.kernel_le_indicator`:
   $$\frac{1}{4\pi R^2}\,\mathbf{1}_{D(0, R)}(u) \le \rho(u) \le \frac{1}{\pi R^2}\,\mathbf{1}_{D(0, 2R)}(u) \qquad \forall u \in \mathbb{C}.$$
   Integrating against $\mu$ gives, for every $z \in \mathbb{C}$:
   $$0 < m := \frac{c}{4\pi R^2} \le \frac{\mu(D(z, R))}{4\pi R^2} \le \mathrm{paperLap}\,\psi(z) \le \frac{\mu(D(z, 2R))}{\pi R^2} \le \frac{K(2R)\,A_0}{\pi R^2} =: M.$$
   (Clearly $m \le M$ since $\mathbb{C}$ is nonempty.) By `isBoundedLapWeight_of_contDiff`, `IsBoundedLapWeight ψ ν m M` holds!

**Step 3: Uniform bound $|\varphi - \psi| \le C$.**
For any $0 < \varepsilon < R/2$, let $\eta_\varepsilon := \mathrm{BOC.kernel}\,((\varepsilon/2)^2)\,(\varepsilon^2)$. Since $\varepsilon^2 < R^2$, `BOC.sFun_le_sFun` gives $\chi_\varepsilon(u) := \frac{1}{\pi}(s_{\eta_\varepsilon}(|u|^2) - s_\rho(|u|^2)) \ge 0$, supported in $D(0, 2R)$, with $\mathrm{paperLap}\,\chi_\varepsilon = \rho - \eta_\varepsilon$. Applying the Master Lemma to `hsub` yields
$$0 \le \psi(z) - (\varphi * \eta_\varepsilon)(z) = \frac{2}{\pi} \int_0^{2R} \frac{M_\varepsilon(t) - M_\rho(t)}{t}\,(\mu(D(z, t))).\mathrm{toReal}\,dt \le \frac{2}{\pi} \int_0^{2R} \frac{(\mu(D(z, t))).\mathrm{toReal}}{t}\,dt \le \frac{2}{\pi}\,B(2R) =: C.$$
Letting $\varepsilon \to 0^+$ (using continuity of $\varphi$ at $z$) gives $0 \le \psi(z) - \varphi(z) \le C$, hence $|\varphi(z) - \psi(z)| \le C$ for all $z \in \mathbb{C}$.

**Step 4: Density invariance $D^\pm_\nu(\Gamma) = D^\pm_\mu(\Gamma)$.**
As in `exists_smooth_mollification`, since $\rho$ is supported in $D(0, 2R)$ with $\int \rho = 1$, we have for all $r > 2R$ and $z \in \mathbb{C}$:
$$\mu(D(z, r - 2R)) \le \nu(D(z, r)) \le \mu(D(z, r + 2R)).$$
We control $\mu(D(z, r + 2R)) / \mu(D(z, r - 2R))$ uniformly in $z$ using only `pos_ball` and $\mu(D(w, 1/2)) \le A_0$:
1. **Quadratic lower bound on $\mu(D(z, r - 2R))$:** For $r > 4R$, consider the lattice points $w_{j, k} = z + 2R(j + i k)$ with $(j, k) \in \mathbb{Z}^2$ and $|j|, |k| \le \lfloor \frac{r - 3R}{2\sqrt{2}\,R} \rfloor$. The open discs $D(w_{j, k}, R)$ are pairwise disjoint and contained in $D(z, r - 2R)$, and each has $\mu$-mass $\ge c$. Counting these lattice points gives a constant $c_1 > 0$ (depending only on $R, c$) such that $\mu(D(z, r - 2R)) \ge c_1 r^2$ for all sufficiently large $r$ and all $z \in \mathbb{C}$.
2. **Linear upper bound on the annulus mass $\mu(D(z, r + 2R) \setminus D(z, r - 2R))$ (for $r > 4R + 2$):** Cover the plane by half-open squares $Q_{a, b} = [a/2, (a+1)/2) + i[b/2, (b+1)/2)$ of side $1/2$ (diagonal $\frac{\sqrt{2}}{2} < 1$, so each $Q_{a, b}$ lies inside a ball of radius $1/2$, hence has $\mu(Q_{a, b}) \le A_0$). Since $r > 4R + 2 > 2R + 1$, any square $Q_{a, b}$ meeting the annulus $A = D(z, r + 2R) \setminus D(z, r - 2R)$ is completely contained in the thickened annulus $A' = D(z, r + 2R + 1) \setminus D(z, r - 2R - 1)$, whose Lebesgue area is $\pi((r + 2R + 1)^2 - (r - 2R - 1)^2) = 4\pi (2R + 1) r$. Since the squares $Q_{a, b}$ are pairwise disjoint of area $1/4$, at most $16\pi(2R + 1) r$ squares meet $A$, so
   $$\mu(D(z, r + 2R) \setminus D(z, r - 2R)) \le 16\pi(2R + 1) A_0\,r =: C_2 r \qquad \forall z \in \mathbb{C}.$$
3. **Ratio $\to 1$:** For all sufficiently large $r$ and all $z \in \mathbb{C}$,
   $$1 \le \frac{\mu(D(z, r + 2R))}{\mu(D(z, r - 2R))} = 1 + \frac{\mu(D(z, r + 2R) \setminus D(z, r - 2R))}{\mu(D(z, r - 2R))} \le 1 + \frac{C_2}{c_1 r} \xrightarrow{r \to \infty} 1.$$
As in Step 6 of `exists_smooth_mollification`, this implies $D^-_\nu(\Gamma) = D^-_\mu(\Gamma)$ and $D^+_\nu(\Gamma) = D^+_\mu(\Gamma)$ for every $\Gamma \subseteq \mathbb{C}$. $\square$
