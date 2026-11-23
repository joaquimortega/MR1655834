# M12 — Sufficiency for All $1 \le p \le \infty$ and Full Theorems 1 & 2

**Lean module:** [`BeurlingDensity/Sufficiency.lean`](../BeurlingDensity/Sufficiency.lean)
**Paper reference:** §2, Theorems 1 and 2 (p. 249)
**Notebook entries:** N-03 (sufficiency for all $1 \le p \le \infty$ follows from $p = 2$ alone)

This module extends the $p = 2$ sufficiency theorems of Berndtsson–Ortega-Cerdà [1] (imported from
M08 as `isInterpolating_two_of_upperDensity_lt` and `isSampling_two_of_lowerDensity_gt`) to **all**
$1 \le p \le \infty$, and then combines them with the necessity results of M10 and M11 to assemble
the full biconditional Theorems 1 and 2:

1. **`BD.theorem2_sufficiency`**: Interpolation sufficiency for $1 \le p \le \infty$, in three lines
   from $p = 2$ on $\varphi - \varepsilon|z|^2$ plus `lemma5` (M09).
2. **`BD.theorem1_top_sufficiency`** and **`BD.theorem1_sufficiency`**: Sampling sufficiency for
   $p = \infty$ and $1 \le p < \infty$, via the single Gaussian-factor trick
   $g_z(w) = f(w) e^{2\varepsilon w \bar{z} - \varepsilon|z|^2}$ on $\varphi + \varepsilon|z|^2$
   (unified across $p = \infty$, $2 \le p < \infty$, and $1 \le p < 2$), together with
   `plancherel_polya` for the upper bound when $p < \infty$.
3. **`BD.theorem1`**, **`BD.theorem1_top`**, **`BD.theorem2`**: Already completely proved (no
   `sorry`) in `Sufficiency.lean` by pairing necessity and sufficiency.

---

## 1. Dependencies

### Project (`BD.*`)

| Declaration | Source module | Import path | Role in M12 |
|---|---|---|---|
| `IsBoundedLapWeight`, `MemFock`, `fockNorm`, `seqNorm`, `IsSampling`, `IsInterpolating`, `IsSeparated`, `IsFiniteUnionSeparated`, `lowerDensity`, `upperDensity`, `criticalDensity` | M00 (`Defs.lean`) | Direct | Core definitions |
| `isBoundedLapWeight_add_quadratic`, `exists_isBoundedLapWeight_sub_quadratic`, `lowerDensity_le_mul_add_quadratic`, `upperDensity_sub_quadratic_le` | M01 (`Regularization.lean`) | Direct | Perturbing $\varphi \mapsto \varphi \pm \varepsilon|z|^2$ while preserving strict density inequalities |
| `lemma1_pointwise` | M02 (`LocalEstimates.lean`) | Direct | Pointwise bound showing $g_z \in \mathcal{F}^2_\psi$ and $|f(z)| e^{-\varphi(z)} \le C_3 \|g_z\|_{\psi,2}$ |
| `plancherel_polya` | M02 (`LocalEstimates.lean`) | Direct | Upper sampling bound $\|f|\Gamma\|_{\varphi,p} \le C_{\mathrm{up}} \|f\|_{\varphi,p}$ for $1 \le p < \infty$ |
| `isInterpolating_two_of_upperDensity_lt`, `isSampling_two_of_lowerDensity_gt` | M08 (`NonstrictDensity.lean`) | Direct | $p = 2$ sufficiency from vendored `BOC.theorem2a` / `BOC.theorem2b` |
| `lemma5` | M09 (`InterpStability.lean`) | Direct | Transferring $p = 2$ interpolation on $\varphi - \varepsilon|z|^2$ to any $1 \le p \le \infty$ on $\varphi$ |
| `theorem2_necessity` | M10 (`InterpNecessity.lean`) | Direct | Necessity half of `theorem2` |
| `theorem1_necessity`, `theorem1_top_necessity` | M11 (`SamplingNecessity.lean`) | Direct | Necessity halves of `theorem1` and `theorem1_top` |

*(Note: `Sufficiency.lean` imports M00, M01, M02, M08, M09, M10, M11 directly; `BOC.theorem2a`/`BOC.theorem2b` enter transitively through M08.)*

### Mathlib

| Declaration / API | Role in M12 |
|---|---|
| `ENNReal.exists_between` | Extracting finite real threshold $\alpha > 2/\pi$ below `lowerDensity μ Γ'` (handling `lowerDensity = ∞` cleanly) |
| `MeasureTheory.lintegral_tsum` | Tonelli's theorem for $\int_{\mathbb{C}} \sum_{\gamma \in \Gamma'} \cdots d\sigma(z)$ |
| `ENNReal.lintegral_mul_le_Lp_mul_Lq` | Discrete Hölder inequality for the $2 \le p < \infty$ sampling case |
| `ENNReal.rpow_add_le_add_rpow` | Subadditivity $\bigl(\sum_\gamma x_\gamma\bigr)^{p/2} \le \sum_\gamma x_\gamma^{p/2}$ for the $1 \le p < 2$ sampling case |
| Polar Gaussian integral $\int_{\mathbb{C}} e^{-\alpha |w - z|^2}\,d\sigma(w) = \pi/\alpha$ | Membership $g_z \in \mathcal{F}^2_\psi$, disjoint-disc row sum, and $z$-integration |

---

## 2. Theorem 2 Sufficiency (`theorem2_sufficiency`)

### Verbatim Lean statement

```lean
/-- **Theorem 2, sufficiency (p. 249):** A uniformly separated sequence `Γ` with
`D^+_φ(Γ) < 2/π` is interpolating for `𝓕^p_φ` for every `1 ≤ p ≤ ∞`. -/
theorem theorem2_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hd : upperDensity μ Γ < criticalDensity) :
    IsInterpolating φ p Γ := sorry
```

### Detailed mathematical proof

**Step 1 (Choose $\varepsilon \in (0, \min(1, m))$ keeping $D^+_{\varphi - \varepsilon|z|^2}(\Gamma) < 2/\pi$).**
Since `upperDensity μ Γ < criticalDensity = ENNReal.ofReal (2 / Real.pi) < ∞`, the real number
$d := (\mathrm{upperDensity}\;\mu\;\Gamma).\mathrm{toReal}$ satisfies $0 \le d < 2/\pi$, so
$1 - \frac{\pi}{2} d > 0$. Define
$$\varepsilon := \min\!\left(1,\; \frac{m}{2}\left(1 - \frac{\pi}{2} d\right)\right).$$
Then:
- $0 < \varepsilon \le 1$;
- $\varepsilon \le \frac{m}{2} < m$;
- $\frac{m}{m - \varepsilon} \cdot d < \frac{2}{\pi}$, because
  $m d < \frac{2}{\pi}(m - \varepsilon) \iff \varepsilon < m(1 - \frac{\pi}{2} d)$, which holds since
  $\varepsilon \le \frac{m}{2}(1 - \frac{\pi}{2} d) < m(1 - \frac{\pi}{2} d)$.

**Step 2 ($p = 2$ interpolation on $\varphi_\varepsilon(z) := \varphi(z) - \varepsilon|z|^2$).**
By `exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm` (M01), there exists a measure $\nu$
such that `IsBoundedLapWeight φ_ε ν (m - ε) (M - ε)` and $\mu = \nu + \varepsilon\,\mathrm{vol}$.
By `upperDensity_sub_quadratic_le hφ hε0.le hεm hμν Γ` (M01):
$$\mathrm{upperDensity}\;\nu\;\Gamma \le \mathrm{ENNReal.ofReal}\!\left(\frac{m}{m - \varepsilon}\right) \cdot \mathrm{upperDensity}\;\mu\;\Gamma = \mathrm{ENNReal.ofReal}\!\left(\frac{m}{m - \varepsilon} d\right) < \mathrm{criticalDensity}.$$
Applying `isInterpolating_two_of_upperDensity_lt` (M08) to $(\varphi_\varepsilon, \nu, \Gamma)$
gives `IsInterpolating φ_ε 2 Γ`.

**Step 3 (Transfer from $p = 2$ on $\varphi_\varepsilon$ to arbitrary $1 \le p \le \infty$ on $\varphi$).**
Apply `lemma5` (M09) to `hφ_ε` with source exponent $2 \ge 1$, target exponent $p' = p \ge 1$, and
parameter $\varepsilon \in (0, 1]$: we obtain
`IsLinearInterpolatingWith (fun z ↦ φ_ε z + ε * ‖z‖ ^ 2) p Γ (K * ε⁻¹)`.
Since $\varphi_\varepsilon(z) + \varepsilon|z|^2 = (\varphi(z) - \varepsilon|z|^2) + \varepsilon|z|^2 = \varphi(z)$
identically, forgetting linearity immediately yields `IsInterpolating φ p Γ`. $\square$

---

## 3. Theorem 1 Sufficiency (`theorem1_top_sufficiency` and `theorem1_sufficiency`)

### Verbatim Lean statements

```lean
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
```

### Detailed mathematical proof (unified via the Gaussian-factor trick)

Both `theorem1_top_sufficiency` and `theorem1_sufficiency` share the exact same core reduction
(Steps 1–3 below), differing only in how the resulting pointwise sum inequality $(\star)$ is
aggregated across $z \in \mathbb{C}$ (Step 4).

**Step 1 (Choose $\varepsilon > 0$ keeping $D^-_{\varphi + \varepsilon|z|^2}(\Gamma') > 2/\pi$).**
Unpack $\Gamma' \subseteq \Gamma$ with uniform separation $\eta > 0$ and
`criticalDensity < lowerDensity μ Γ'`. By `ENNReal.exists_between`, choose $t \in \mathbb{R}_{\ge 0\infty}$
with `criticalDensity < t < lowerDensity μ Γ'`. Then $t < \infty$, so $\alpha := t.\mathrm{toReal}$
satisfies $\alpha > 2/\pi$ and `ENNReal.ofReal α < lowerDensity μ Γ'` (handling both finite and
infinite `lowerDensity μ Γ'` uniformly). Set
$$\varepsilon := \frac{m}{2}\left(\frac{\pi \alpha}{2} - 1\right) > 0.$$
Then $(1 + \varepsilon/m) \cdot (2/\pi) = \frac{2}{\pi} + \frac{1}{2}(\alpha - \frac{2}{\pi}) < \alpha$.
By `lowerDensity_le_mul_add_quadratic hφ hε.le Γ'` (M01), writing $\mu_\varepsilon := \mu + \varepsilon\,\mathrm{vol}$:
$$\mathrm{ENNReal.ofReal}\!\left(1 + \frac{\varepsilon}{m}\right) \cdot \mathrm{criticalDensity} < \mathrm{ENNReal.ofReal}\;\alpha < \mathrm{lowerDensity}\;\mu\;\Gamma' \le \mathrm{ENNReal.ofReal}\!\left(1 + \frac{\varepsilon}{m}\right) \cdot \mathrm{lowerDensity}\;\mu_\varepsilon\;\Gamma'.$$
Cancelling the strictly positive finite factor $\mathrm{ENNReal.ofReal}(1 + \varepsilon/m)$ yields
$$\mathrm{criticalDensity} < \mathrm{lowerDensity}\;\mu_\varepsilon\;\Gamma'.$$

**Step 2 ($p = 2$ sampling on $\psi(w) := \varphi(w) + \varepsilon|w|^2$).**
By `isBoundedLapWeight_add_quadratic hφ hε.le` (M01), $\psi$ satisfies
`IsBoundedLapWeight ψ μ_ε (m + ε) (M + ε)`. By `isSampling_two_of_lowerDensity_gt` (M08), $\Gamma'$
is sampling for $\mathcal{F}^2_\psi$: there exists $C_2 > 0$ such that for every $g \in \mathcal{F}^2_\psi$,
$$\|g\|_{\psi, 2}^2 = \int_{\mathbb{C}} |g(w)|^2 e^{-2\psi(w)}\, d\sigma(w) \le C_2^2 \sum_{\gamma \in \Gamma'} |g(\gamma)|^2 e^{-2\psi(\gamma)}. \tag{12.1}$$

**Step 3 (The Gaussian shift function $g_z$ and unified pointwise inequality $(\star)$).**
Let $1 \le p \le \infty$, let $f \in \mathcal{F}^p_\varphi$, and fix any $z \in \mathbb{C}$. Define
the entire function
$$g_z(w) := f(w)\, \exp\!\bigl(2\varepsilon w \bar{z} - \varepsilon |z|^2\bigr).$$
Using the exact real-part identity
$$2\varepsilon \operatorname{Re}(w \bar{z}) - \varepsilon |z|^2 - \varepsilon |w|^2 = -\varepsilon |w - z|^2,$$
we obtain for every $w \in \mathbb{C}$:
$$|g_z(w)|\, e^{-\psi(w)} = |f(w)|\, e^{-\varphi(w)}\, e^{-\varepsilon |w - z|^2}. \tag{12.2}$$

- **Membership $g_z \in \mathcal{F}^2_\psi$:** By `lemma1_pointwise M` (M02), there is $C_1 = C_1(M) > 0$
  with $|f(w)| e^{-\varphi(w)} \le C_1 \|f\|_{\varphi,p}$ for all $w \in \mathbb{C}$. Hence by (12.2),
  $$\int_{\mathbb{C}} |g_z(w)|^2 e^{-2\psi(w)}\, d\sigma(w) \le C_1^2 \|f\|_{\varphi,p}^2 \int_{\mathbb{C}} e^{-2\varepsilon |w - z|^2}\, d\sigma(w) = C_1^2 \|f\|_{\varphi,p}^2 \cdot \frac{\pi}{2\varepsilon} < \infty,$$
  so $g_z \in \mathcal{F}^2_\psi$.
- **Pointwise evaluation at $w = z$:** Notice $|g_z(z)| e^{-\psi(z)} = |f(z)| e^{-\varphi(z)}$ by
  (12.2). Applying `lemma1_pointwise (M + ε)` (M02) to $g_z \in \mathcal{F}^2_\psi$ (with constant
  $C_3 := C_1(M + \varepsilon) > 0$) and then applying (12.1) yields:
  $$|f(z)|\, e^{-\varphi(z)} = |g_z(z)|\, e^{-\psi(z)} \le C_3 \|g_z\|_{\psi, 2} \le C_3 C_2 \|g_z | \Gamma'\|_{\psi, 2}.$$
  Squaring both sides and substituting (12.2) at $w = \gamma \in \Gamma'$ gives the unified pointwise
  sampling inequality, valid for **every** $1 \le p \le \infty$, **every** $f \in \mathcal{F}^p_\varphi$,
  and **every** $z \in \mathbb{C}$:
  $$\bigl(|f(z)|\, e^{-\varphi(z)}\bigr)^2 \le (C_3 C_2)^2 \sum_{\gamma \in \Gamma'} |f(\gamma)|^2\, e^{-2\varphi(\gamma)}\, e^{-2\varepsilon |\gamma - z|^2}. \tag{$\star$}$$

Also record the explicit uniform discrete Gaussian sum bound over the $\eta$-separated set $\Gamma'$ (proved
by averaging $e^{-2\varepsilon|\gamma - z|^2} \le e^{\varepsilon \eta^2 / 2} e^{-\varepsilon|w - z|^2}$
over the pairwise disjoint discs $B(\gamma, \eta/2)$ as in M09, Step 3 of `lemma5`), setting $S_0 := \frac{4 e^{\varepsilon \eta^2 / 2}}{\varepsilon \eta^2} > 0$:
$$\forall z \in \mathbb{C}, \qquad \sum_{\gamma \in \Gamma'} e^{-2\varepsilon |\gamma - z|^2} \le \frac{4 e^{\varepsilon \eta^2 / 2}}{\pi \eta^2} \int_{\mathbb{C}} e^{-\varepsilon |w|^2}\, d\sigma(w) = S_0. \tag{12.3}$$

**Step 4 (Case analysis in $p$).**

- **Case 1: $p = \infty$ (`theorem1_top_sufficiency`).**
  In $(\star)$, bound $|f(\gamma)|^2 e^{-2\varphi(\gamma)} \le \|f|\Gamma'\|_{\varphi,\infty}^2$ and
  apply (12.3):
  $$\bigl(|f(z)|\, e^{-\varphi(z)}\bigr)^2 \le (C_3 C_2)^2 S_0\, \|f|\Gamma'\|_{\varphi,\infty}^2.$$
  Taking square roots, then taking $\sup_{z \in \mathbb{C}}$, and using $\Gamma' \subseteq \Gamma$:
  $$\|f\|_{\varphi,\infty} \le C_3 C_2 \sqrt{S_0}\, \|f|\Gamma'\|_{\varphi,\infty} \le C_3 C_2 \sqrt{S_0}\, \|f|\Gamma\|_{\varphi,\infty}.$$
  This proves `IsSampling φ ∞ Γ`.

- **Case 2: $2 \le p < \infty$ (lower bound for `theorem1_sufficiency`).**
  Let $r := p.\mathrm{toReal} / 2 \in [1, \infty)$. Write $a_\gamma := |f(\gamma)|^2 e^{-2\varphi(\gamma)}$
  and $K(z, \gamma) := e^{-2\varepsilon|\gamma - z|^2}$. Raising $(\star)$ to the power $r$ and
  applying discrete Hölder's inequality (`ENNReal.lintegral_mul_le_Lp_mul_Lq` with conjugate exponent
  $r' = r/(r - 1)$ when $r > 1$, and trivially when $r = 1$) together with (12.3):
  $$\begin{aligned}
  |f(z)|^{2r} e^{-2r \varphi(z)}
  &\le (C_3 C_2)^{2r} \left(\sum_{\gamma \in \Gamma'} a_\gamma K(z, \gamma)\right)^r \\
  &\le (C_3 C_2)^{2r} \left(\sum_{\gamma \in \Gamma'} a_\gamma^r K(z, \gamma)\right) \left(\sum_{\gamma \in \Gamma'} K(z, \gamma)\right)^{r - 1} \\
  &\le (C_3 C_2)^{2r} S_0^{r - 1} \sum_{\gamma \in \Gamma'} |f(\gamma)|^{2r} e^{-2r \varphi(\gamma)} e^{-2\varepsilon |\gamma - z|^2}.
  \end{aligned}$$
  Integrating over $z \in \mathbb{C}$ and applying Tonelli's theorem (`MeasureTheory.lintegral_tsum`):
  $$\int_{\mathbb{C}} |f(z)|^{p} e^{-p \varphi(z)}\, d\sigma(z) \le (C_3 C_2)^p S_0^{p/2 - 1} \sum_{\gamma \in \Gamma'} |f(\gamma)|^p e^{-p \varphi(\gamma)} \int_{\mathbb{C}} e^{-2\varepsilon |\gamma - z|^2}\, d\sigma(z) = (C_3 C_2)^p S_0^{p/2 - 1} \frac{\pi}{2\varepsilon}\, \|f|\Gamma'\|_{\varphi,p}^p.$$
  Taking $p$-th roots gives $\|f\|_{\varphi,p} \le C_{\mathrm{low}} \|f|\Gamma'\|_{\varphi,p} \le C_{\mathrm{low}} \|f|\Gamma\|_{\varphi,p}$
  with $C_{\mathrm{low}} := C_3 C_2 S_0^{\frac{1}{2} - \frac{1}{p}} (\pi / (2\varepsilon))^{1/p}$.

- **Case 3: $1 \le p < 2$ (lower bound for `theorem1_sufficiency`).**
  Let $\alpha := p.\mathrm{toReal} / 2 \in [1/2, 1)$. By elementary subadditivity
  $(u + v)^\alpha \le u^\alpha + v^\alpha$ (`ENNReal.rpow_add_le_add_rpow`), induction over finite
  sums and monotone convergence (`ENNReal.tsum_eq_iSup_sum`) yield
  $\bigl(\sum_{\gamma \in \Gamma'} x_\gamma\bigr)^\alpha \le \sum_{\gamma \in \Gamma'} x_\gamma^\alpha$
  for any nonnegative family $(x_\gamma)$. Raising $(\star)$ to the power $\alpha = p/2$ gives:
  $$|f(z)|^p e^{-p \varphi(z)} \le (C_3 C_2)^p \left(\sum_{\gamma \in \Gamma'} |f(\gamma)|^2 e^{-2\varphi(\gamma)} e^{-2\varepsilon |\gamma - z|^2}\right)^{p/2} \le (C_3 C_2)^p \sum_{\gamma \in \Gamma'} |f(\gamma)|^p e^{-p \varphi(\gamma)} e^{-\varepsilon p |\gamma - z|^2}.$$
  Integrating over $z \in \mathbb{C}$ and applying Tonelli's theorem (`MeasureTheory.lintegral_tsum`):
  $$\int_{\mathbb{C}} |f(z)|^p e^{-p \varphi(z)}\, d\sigma(z) \le (C_3 C_2)^p \sum_{\gamma \in \Gamma'} |f(\gamma)|^p e^{-p \varphi(\gamma)} \int_{\mathbb{C}} e^{-\varepsilon p |\gamma - z|^2}\, d\sigma(z) = (C_3 C_2)^p \frac{\pi}{\varepsilon p}\, \|f|\Gamma'\|_{\varphi,p}^p.$$
  Taking $p$-th roots gives $\|f\|_{\varphi,p} \le C_{\mathrm{low}} \|f|\Gamma'\|_{\varphi,p} \le C_{\mathrm{low}} \|f|\Gamma\|_{\varphi,p}$
  with $C_{\mathrm{low}} := C_3 C_2 (\pi / (\varepsilon p))^{1/p}$.

- **Upper bound for $1 \le p < \infty$ (`theorem1_sufficiency`):**
  Since `hfin : IsFiniteUnionSeparated Γ`, `plancherel_polya hφ hfin hp hp'` (M02) yields
  $C_{\mathrm{up}} : \mathbb{R}_{\ge 0}$ such that $\|f|\Gamma\|_{\varphi,p} \le C_{\mathrm{up}} \|f\|_{\varphi,p}$
  for all $f \in \mathcal{F}^p_\varphi$. Setting $C := \max(1, \max(C_{\mathrm{up}}, C_{\mathrm{low}})) > 0$
  simultaneously satisfies $C^{-1} \|f|\Gamma\|_{\varphi,p} \le \|f\|_{\varphi,p}$ and
  $\|f\|_{\varphi,p} \le C \|f|\Gamma\|_{\varphi,p}$ for all $f \in \mathcal{F}^p_\varphi$, proving
  `IsSampling φ p Γ`. $\square$

---

## 4. Assembly of Full Theorems 1 and 2 (`theorem1`, `theorem1_top`, `theorem2`)

The three biconditional main theorems are assembled directly in `Sufficiency.lean` (already complete
without `sorry`) by pairing M10–M11 necessity with M12 sufficiency:

### Verbatim Lean statements

```lean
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
```
