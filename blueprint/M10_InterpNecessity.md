# M10 — Strict Necessary Conditions for Interpolation (Section 6, Theorem 2 Necessity)

**Lean module:** [`BeurlingDensity/InterpNecessity.lean`](../BeurlingDensity/InterpNecessity.lean)
**Paper reference:** §6, inequality (6.1) and proof of Theorem 2 necessity (pp. 259–264)
**Notebook entries:** N-19 (fixed $\delta$ independent of $\varepsilon$), N-21 (restored $+\log R$ in Case 1; $\tau > 4M$ in the final convolution)

This module proves the strict necessity half of Theorem 2 for all $1 \le p \le \infty$:
if $\Gamma$ is interpolating for $\mathcal{F}^p_\varphi$, then $\Gamma$ is uniformly separated and
$D^+_\varphi(\Gamma) < 2/\pi$. The proof proceeds in two theorems:

1. **`BD.jensen_density_bound`**: The repaired integrated Jensen–Riesz inequality (6.1), using a
   *fixed* shift $\delta \in (0, 1]$ independent of $R$ and $\varepsilon$ (made possible by the
   repaired nonlinear Lemma 6 of M09) and restoring the missing $+\log R$ term from Case 1.
2. **`BD.theorem2_necessity`**: Setting $\varepsilon = 1/r_0^2$, choosing $r_0 \ge 4$ large enough
   that $\tau(r_0) > 4M$ (repairing the gap on pp. 263–264, N-21), and convolving over $D(z, R)$ via
   Fubini/Tonelli yields an explicit strict gap $D^+_\varphi(\Gamma) \le \frac{2}{\pi} - \frac{\tau - 4M}{\pi M (r_0^2 - 4)} < \frac{2}{\pi}$.

---

## 1. Dependencies

### Project (`BD.*`)

| Declaration | Source module | Import path | Role in M10 |
|---|---|---|---|
| `IsBoundedLapWeight`, `MemFock`, `fockNorm`, `seqNorm`, `IsInterpolating`, `interpConst`, `IsSeparated`, `densityQuot`, `upperDensity`, `criticalDensity` | M00 (`Defs.lean`) | Direct | Core definitions |
| `riesz_jensen` | M01 (`Regularization.lean`) | Direct | $\operatorname{circleAverage}(\varphi, z, R) - \varphi(z) = \frac{2}{\pi}\int_0^R \frac{\mu(D(z,s))}{s}\,ds$ |
| `isBoundedLapWeight_add_quadratic` | M01 (`Regularization.lean`) | Direct | Bounded Laplacian weight for $\psi_{z,\varepsilon}(w) = \varphi(w) + \varepsilon|w - z|^2$ |
| `lemma1_pointwise` | M02 (`LocalEstimates.lean`) | Direct | Uniform pointwise upper bound $|f(w)| \le C_1 \|f\|_{\psi_{z,\varepsilon}, p} e^{\psi_{z,\varepsilon}(w)}$ |
| `prop3` | M04 (`BasicNecessary.lean`) | Direct | Uniform separation $\eta > 0$ of $\Gamma$ (ensuring finiteness of $\Gamma \cap B(z, s)$ and separation of perturbed $\Gamma'$) |
| `lemma6` | M09 (`InterpStability.lean`) | Direct | Nonlinear perturbation stability in $\mathcal{F}^p_\varphi$ with fixed $\delta_6, C_0$ independent of $\varepsilon$ |
| `lemma7_function_uniform` | M09 (`InterpStability.lean`) | Direct | Uniform vanishing peak function $f \in \mathcal{F}^p_{\varphi + \varepsilon|w - z|^2}$ in Case 2 |

### Mathlib

| Declaration / API | Role in M10 |
|---|---|
| `AnalyticOnNhd.circleAverage_log_norm` | Jensen's formula relating $\operatorname{circleAverage}(\log\|f\|, z, R) - \log\|f(z)\|$ to the divisor sum |
| `circleAverage_congr_codiscreteWithin`, `circleAverage_mono` | Handling zeros of $f$ on $\partial D(z, R)$ (where `Real.log 0 = 0`) before bounding $\operatorname{circleAverage}(\log\|f\|, z, R)$ |
| `AnalyticOnNhd.meromorphicOn.circleIntegrable_log_norm` | Circle integrability of $\log\|f\|$ on $\partial D(z, R)$ |
| `MeasureTheory.integral_comp_add_right` | Change of variables $t = s + \delta_s$ on `Ioo 2 R` |
| `MeasureTheory.integral_integral_swap`, `Measurable.lintegral_prod_right'` | Fubini/Tonelli convolution of the pointwise inequality over $w \in D(z, R)$ (LHS is a finite sum over $\Gamma \cap B(z, R + r_0)$) |
| `Complex.volume_ball` / `Measure.addHaar_ball` | Exact disc area $\sigma(D(z, r)) = \pi r^2$ and annulus area $4\pi r_0 R$ |
| `Real.isLittleO_log_rpow_atTop`, `Filter.limsup_le_of_le` | Showing $\tau(r) = \delta m r - (2K+1)\log r - 1 \to \infty$ (Step 1) and passing to `upperDensity μ Γ < criticalDensity` |

---

## 2. Repaired Jensen–Riesz Inequality (`jensen_density_bound`)

### Verbatim Lean statement

```lean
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
```

### Detailed mathematical proof

Write $n_\Gamma(z, s) := \#(\Gamma \cap B(z, s))$. Since $\Gamma$ is uniformly separated (`prop3`),
$\Gamma \cap B(z, s)$ is finite for every $z \in \mathbb{C}$ and $s \in \mathbb{R}$, so `Set.ncard`
coincides with the exact cardinality.

**Step 1 (Choosing a fixed shift $\delta$ independent of $R$, $\varepsilon$, and $z$).**
1. By `prop3 hφ hp hI`, there exists $\eta > 0$ such that $|a - b| \ge \eta$ for all distinct
   $a, b \in \Gamma$.
2. By `lemma6 hφ hp hI`, there exist $\delta_6 > 0$ and $C_0 : \mathbb{R}_{\ge 0}$ ($C_0 > 0$) such
   that every perturbation $e : \Gamma \to \mathbb{C}$ satisfying $|e(\gamma) - \gamma| < \delta_6$
   for all $\gamma \in \Gamma$ is injective and produces an interpolating sequence
   $\Gamma' = \mathrm{range}(e)$ for $\mathcal{F}^p_\varphi$ with `interpConst φ p Γ' ≤ C₀`.
3. Define the fixed auxiliary parameter
   $$\delta_1 := \min(1,\; \delta_6,\; \eta) > 0, \qquad \delta := \frac{\delta_1}{4} \in \left(0, \frac{1}{4}\right] \subseteq (0, 1].$$
   Observe the inequalities guaranteed by this choice:
   - $\delta_1 / 2 \le \delta_6 / 2 < \delta_6$ and $\delta_1 / 4 < \delta_6$;
   - $\delta_1 \le \eta$, so $\eta - \delta_1 / 2 \ge \eta / 2 > 0$.
4. Apply `lemma7_function_uniform` (M09) with separation $\eta' := \eta/2 > 0$, distance
   $\delta' := \delta_1/4 > 0$, and constant $C_0$ to obtain a uniform constant $K_7 > 0$.
5. Apply `lemma1_pointwise (M + 1)` (M02) to obtain $C_1 = C_1(M + 1) > 0$.
6. Set
   $$C_* := \max(C_0 + 1,\; K_7) > 0, \qquad K := \frac{1}{2} + \frac{\max\bigl(0,\, \log(C_1 C_*)\bigr)}{\log 2} > 0.$$
   Notice that $\delta$ and $K$ depend *only* on $(\varphi, M, p, \Gamma)$, not on $R, \varepsilon, z$.

**Step 2 (Constructing a shifted test function $f$ at a given $(z, \varepsilon)$ — Cases 1 and 2).**
Fix $R \ge 4$, $0 < \varepsilon \le 1/2$, and $z \in \mathbb{C}$. Set
$$\psi_{z,\varepsilon}(w) := \varphi(w) + \varepsilon |w - z|^2.$$
We split into two cases according to the distance $d(z, \Gamma) := \inf_{\gamma \in \Gamma} |z - \gamma|$:

- **Case 1: There exists $\gamma_0 \in \Gamma$ with $|z - \gamma_0| < \delta_1 / 2$.**
  Such a $\gamma_0$ is unique, because for any $\gamma \in \Gamma \setminus \{\gamma_0\}$,
  $$|\gamma - z| \ge |\gamma - \gamma_0| - |z - \gamma_0| > \eta - \frac{\delta_1}{2} \ge \frac{\delta_1}{2} > 0.$$
  Define the perturbation $e : \Gamma \to \mathbb{C}$ by moving $\gamma_0$ to $z$ and moving every
  other $\gamma \in \Gamma \setminus \{\gamma_0\}$ radially towards $z$ by distance $\delta_1/2$:
  $$e(\gamma_0) := z, \qquad e(\gamma) := \gamma - \frac{\delta_1}{2} \frac{\gamma - z}{|\gamma - z|} \quad (\gamma \in \Gamma \setminus \{\gamma_0\}).$$
  Then:
  - $|e(\gamma_0) - \gamma_0| = |z - \gamma_0| < \delta_1/2 < \delta_6$, and for $\gamma \neq \gamma_0$,
    $|e(\gamma) - \gamma| = \delta_1/2 < \delta_6$.
  - For every $\gamma \neq \gamma_0$, since $|\gamma - z| > \delta_1/2$, we have
    $|e(\gamma) - z| = |\gamma - z| - \delta_1/2 > 0$ (in particular $e(\gamma) \neq z$).
  - By `lemma6`, $e$ is injective and $\Gamma' := \mathrm{range}(e)$ (which contains $z = e(\gamma_0)$)
    is interpolating for $\mathcal{F}^p_\varphi$ with `interpConst φ p Γ' ≤ C₀ < C₀ + 1`.
  - Apply interpolation on $\Gamma'$ in $\mathcal{F}^p_\varphi$ to the datum
    $a(w) := e^{\varphi(z)} \mathbf{1}_{\{w = z\}}$, whose $\ell^p_\varphi(\Gamma')$ norm is $1$.
    We obtain an entire function $f \in \mathcal{F}^p_\varphi$ with:
    $$f(z) = e^{\varphi(z)}, \qquad f(\gamma') = 0 \quad (\forall \gamma' \in \Gamma' \setminus \{z\}), \qquad \|f\|_{\varphi,p} \le C_0 + 1.$$
    Since $\varepsilon |w - z|^2 \ge 0$ and $\varepsilon \le 1/2 < 1$, we also have
    $f \in \mathcal{F}^p_{\psi_{z,\varepsilon}}$ with
    $$\|f\|_{\psi_{z,\varepsilon}, p} \le \|f\|_{\varphi,p} \le C_0 + 1 \le C_*\, \varepsilon^{-1/2}.$$
  - **Zero counting in Case 1 (restoring the $+1$ of NOTEBOOK N-21):**
    For every $s > 0$, if $\gamma \in (\Gamma \setminus \{\gamma_0\}) \cap B(z, s + \delta_1/2)$,
    then $|e(\gamma) - z| = |\gamma - z| - \delta_1/2 < s$ and $e(\gamma) \in \Gamma' \setminus \{z\}$,
    so $e(\gamma)$ is a zero of $f$ in $B(z, s)$. Because $e$ is injective and $\gamma_0$ itself is
    *not* a zero of $f$ ($f(z) = e^{\varphi(z)} \neq 0$), counting zeros of $f$ in $B(z, s)$ with
    multiplicity ($n_f(z, s) := \sum_{u \in B(z, s)} \operatorname{ord}_u(f)$) yields:
    $$n_\Gamma(z, s + \delta) \le n_\Gamma(z, s + \delta_1/2) \le 1 + \#\bigl((\Gamma \setminus \{\gamma_0\}) \cap B(z, s + \delta_1/2)\bigr) \le n_f(z, s) + 1. \tag{10.1a}$$

- **Case 2: For every $\gamma \in \Gamma$, $|z - \gamma| \ge \delta_1 / 2$.**
  Define $e : \Gamma \to \mathbb{C}$ by moving *every* point of $\Gamma$ radially towards $z$ by
  distance $\delta = \delta_1/4$:
  $$e(\gamma) := \gamma - \frac{\delta_1}{4} \frac{\gamma - z}{|\gamma - z|} \qquad (\gamma \in \Gamma).$$
  Then:
  - $|e(\gamma) - \gamma| = \delta_1/4 < \delta_6$ for all $\gamma \in \Gamma$.
  - Since $|\gamma - z| \ge \delta_1/2$, we have $|e(\gamma) - z| = |\gamma - z| - \delta_1/4 \ge \delta_1/4$
    for all $\gamma \in \Gamma$.
  - For distinct $\gamma_1, \gamma_2 \in \Gamma$,
    $|e(\gamma_1) - e(\gamma_2)| \ge |\gamma_1 - \gamma_2| - 2(\delta_1/4) \ge \eta - \delta_1/2 \ge \eta/2$,
    so $\Gamma' := \mathrm{range}(e)$ is $(\eta/2)$-separated.
  - By `lemma6`, $e$ is injective, $\Gamma'$ is interpolating for $\mathcal{F}^p_\varphi$, and
    `interpConst φ p Γ' ≤ C₀`.
  - Applying `lemma7_function_uniform` (with separation $\eta/2$, distance $\delta_1/4$, bound $C_0$,
    and $\varepsilon \in (0, 1/2] \subseteq (0, 1]$) produces $f \in \mathcal{F}^p_{\psi_{z,\varepsilon}}$
    satisfying:
    $$f(z) = e^{\varphi(z)}, \qquad f(\gamma') = 0 \quad (\forall \gamma' \in \Gamma'), \qquad \|f\|_{\psi_{z,\varepsilon}, p} \le K_7 \varepsilon^{-1/2} \le C_*\, \varepsilon^{-1/2}.$$
  - **Zero counting in Case 2:** For every $s > 0$ and every $\gamma \in \Gamma \cap B(z, s + \delta)$,
    $|e(\gamma) - z| = |\gamma - z| - \delta < s$ and $f(e(\gamma)) = 0$. By injectivity of $e$,
    $$n_\Gamma(z, s + \delta) \le n_f(z, s) \le n_f(z, s) + 1. \tag{10.1b}$$

In **both** cases we therefore have an entire function $f \in \mathcal{F}^p_{\psi_{z,\varepsilon}}$
with $f(z) = e^{\varphi(z)} \neq 0$, $\|f\|_{\psi_{z,\varepsilon}, p} \le C_* \varepsilon^{-1/2}$,
and $n_\Gamma(z, s + \delta) \le n_f(z, s) + 1$ for all $s > 0$.

**Step 3 (Jensen's formula + Riesz–Jensen formula).**
Since $f$ is entire and $f(z) = e^{\varphi(z)} \neq 0$, `AnalyticOnNhd.circleAverage_log_norm`
applied on $\overline{B(z, R)}$ gives:
$$\operatorname{circleAverage}(\log |f|, z, R) - \log |f(z)| = \sum_{u} \operatorname{div}_f\bigl(\overline{B(z, R)}\bigr)(u)\, \log\!\left(\frac{R}{|z - u|}\right).$$
The divisor $\operatorname{div}_f(\overline{B(z, R)})$ has finite support in $\overline{B(z, R)} \setminus \{z\}$
(as $f(z) \neq 0$) and nonnegative integer values $\operatorname{ord}_u(f)$. For each $u$ with
$0 < |z - u| \le R$, we have the elementary integral identity
$$\log\!\left(\frac{R}{|z - u|}\right) = \int_{|z - u|}^R \frac{ds}{s} = \int_0^R \mathbf{1}_{\{|z - u| < s\}}\, \frac{ds}{s}$$
(the single point $s = |z - u|$ has measure zero, and both sides vanish if $|z - u| = R$). Interchanging
the finite sum and the integral over $s \in (0, R)$ gives:
$$\int_0^R \frac{n_f(z, s)}{s}\, ds = \operatorname{circleAverage}(\log |f|, z, R) - \varphi(z). \tag{10.2}$$

Next, to apply `lemma1_pointwise (M + 1)` without needing a shifted-quadratic Laplacian lemma, conjugate $f$ by the exact isometry
$$F(w) := \exp\!\bigl(\varepsilon(2\bar{z} w - |z|^2)\bigr)\, f(w).$$
Since $|w - z|^2 - |w|^2 = \operatorname{Re}(-2\bar{z} w + |z|^2)$, we have $|F(w)| e^{-(\varphi(w) + \varepsilon|w|^2)} = |f(w)| e^{-\psi_{z,\varepsilon}(w)}$ identically for all $w \in \mathbb{C}$, so `MemFock (φ + ε|·|²) p F` with exact norm $\|F\|_{\varphi + \varepsilon|\cdot|^2, p} = \|f\|_{\psi_{z,\varepsilon}, p}$. By `isBoundedLapWeight_add_quadratic hφ hε.le` (M01) and weakening $M + \varepsilon \le M + 1$ (since $\varepsilon \le 1/2 < 1$), `lemma1_pointwise (M + 1)` applied to $F$ yields, for every $w \in \mathbb{C}$,
$$|f(w)| \le C_1 \|f\|_{\psi_{z,\varepsilon}, p}\, e^{\psi_{z,\varepsilon}(w)} \le C_1 C_*\, \varepsilon^{-1/2}\, e^{\varphi(w) + \varepsilon |w - z|^2}.$$
Set $U(w) := \varphi(w) + \varepsilon R^2 + \log(C_1 C_*) + \frac{1}{2}\log\frac{1}{\varepsilon}$. On the circle $|w - z| = R$, whenever $f(w) \ne 0$, taking logarithms (`Real.log_le_log`) gives $\log|f(w)| \le U(w)$. *(Caveat for Lean: at any zero $w_0 \in \operatorname{sphere} z R$ of $f$, `Real.log 0 = 0` could exceed $U(w_0)$ if $U(w_0) < 0$, so `circleAverage_mono` cannot be applied directly to $\log|f|$.)* Because $f$ is entire and $f(z) = e^{\varphi(z)} \ne 0$, the zero set $Z_f := \{w \in \operatorname{sphere} z R \mid f(w) = 0\}$ is finite (discrete in the compact sphere). Defining $g_1(w) := \text{if } f(w) = 0 \text{ then } U(w) \text{ else } \log|f(w)|$, we have $g_1(w) \le U(w)$ **everywhere** on $\operatorname{sphere} z R$ and $g_1 = \log|f|$ on `codiscreteWithin (sphere z R)`. Hence `circleAverage_congr_codiscreteWithin` followed by `circleAverage_mono` (using `AnalyticOnNhd.meromorphicOn.circleIntegrable_log_norm` and continuity of $U$) gives
$$\operatorname{circleAverage}(\log|f|, z, R) = \operatorname{circleAverage}(g_1, z, R) \le \operatorname{circleAverage}(U, z, R).$$
Substituting into (10.2) and applying `riesz_jensen hφ z` (M01) gives:
$$\int_0^R \frac{n_f(z, s)}{s}\, ds \le \frac{2}{\pi}\int_0^R \frac{\mu(B(z, s))}{s}\, ds + \varepsilon R^2 + \log(C_1 C_*) + \frac{1}{2}\log\frac{1}{\varepsilon}.$$
Since $\frac{2}{\pi}\int_0^R \frac{\varepsilon \pi s^2}{s}\, ds = 2\varepsilon \int_0^R s\, ds = \varepsilon R^2$,
and since $0 < \varepsilon \le 1/2$ implies $\log(1/\varepsilon) \ge \log 2 > 0$, we have
$$\log(C_1 C_*) + \frac{1}{2}\log\frac{1}{\varepsilon} \le \left(\frac{1}{2} + \frac{\max(0, \log(C_1 C_*))}{\log 2}\right) \log\frac{1}{\varepsilon} = K \log\frac{1}{\varepsilon}.$$
Thus:
$$\int_0^R \frac{n_f(z, s)}{s}\, ds \le \frac{2}{\pi}\int_0^R \frac{\mu(B(z, s)) + \varepsilon \pi s^2}{s}\, ds + K \log\frac{1}{\varepsilon}. \tag{10.3}$$

**Step 4 (Change of variables $t = s + \delta$).**
Substitute $t = s + \delta$ into the integral on $(2, R)$. Since $R \ge 4$ and $0 < \delta \le 1/4 < 1$,
as $t$ ranges over $(2, R)$, $s = t - \delta$ ranges over $(2 - \delta, R - \delta) \subseteq (1, R) \subseteq (0, R)$.
For every $s \in (2 - \delta, R - \delta)$ we have $0 < s + \delta < R$, hence
$$\frac{1}{s + \delta} = \frac{1}{s}\left(1 - \frac{\delta}{s + \delta}\right) \le \frac{1}{s}\left(1 - \frac{\delta}{R}\right),$$
with $0 < 1 - \delta/R < 1$. Combining this with (10.1a)–(10.1b) and (10.3):
$$\begin{aligned}
\int_2^R \frac{n_\Gamma(z, t)}{t}\, dt
&= \int_{2 - \delta}^{R - \delta} \frac{n_\Gamma(z, s + \delta)}{s + \delta}\, ds \\
&\le \left(1 - \frac{\delta}{R}\right) \int_{2 - \delta}^{R - \delta} \frac{n_f(z, s) + 1}{s}\, ds \\
&\le \left(1 - \frac{\delta}{R}\right) \int_0^R \frac{n_f(z, s)}{s}\, ds + \left(1 - \frac{\delta}{R}\right) \int_1^R \frac{ds}{s} \\
&\le \left(1 - \frac{\delta}{R}\right)\frac{2}{\pi}\int_0^R \frac{\mu(B(z, s)) + \varepsilon \pi s^2}{s}\, ds + K \log\frac{1}{\varepsilon} + \log R,
\end{aligned}$$
where in the last step we used $1 - \delta/R \le 1$, $K \log(1/\varepsilon) \ge 0$, and
$\int_1^R \frac{ds}{s} = \log R \ge 0$. $\square$

---

## 3. Theorem 2 Necessity (`theorem2_necessity`)

### Verbatim Lean statement

```lean
/-- **Theorem 2, necessity (pp. 249, 259–264):** If `Γ` is interpolating for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`), then `Γ` is uniformly separated and `D^+_φ(Γ) < 2/π`. -/
theorem theorem2_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    IsSeparated Γ ∧ upperDensity μ Γ < criticalDensity := sorry
```

### Detailed mathematical proof

Uniform separation `IsSeparated Γ` is immediate from `prop3 hφ hp hI`. It remains to prove
$D^+_\varphi(\Gamma) < 2/\pi$.

**Step 1 (Setting $\varepsilon = 1/r_0^2$ and choosing $r_0$ with $\tau > 4M$, NOTEBOOK N-21).**
Let $\delta \in (0, 1]$ and $K > 0$ be the constants from `jensen_density_bound hφ hp hI`.
For any $r \ge 4$, set $\varepsilon := 1/r^2$, which satisfies $0 < \varepsilon \le 1/16 \le 1/2$.
Observe the exact evaluations:
- $\frac{2}{\pi}\int_0^r \frac{\varepsilon \pi s^2}{s}\, ds = \varepsilon r^2 = 1$;
- $\log(1/\varepsilon) = \log(r^2) = 2\log r$;
- since $\mu(B(w, s)) \ge m\,\sigma(B(w, s)) = m \pi s^2$ for every $w \in \mathbb{C}$ and $s > 0$,
  $$\frac{2}{\pi}\int_0^r \frac{\mu(B(w, s))}{s}\, ds \ge \frac{2}{\pi}\int_0^r m\pi s\, ds = m r^2.$$

Applying `jensen_density_bound` at $(r, \varepsilon = 1/r^2, w)$ and expanding $(1 - \delta/r)$ on
the $\mu$-term while bounding $(1 - \delta/r) \cdot 1 \le 1$ on the $\varepsilon$-term gives, for
every $w \in \mathbb{C}$:
$$\begin{aligned}
\int_2^r \frac{n_\Gamma(w, s)}{s}\, ds
&\le \frac{2}{\pi}\int_0^r \frac{\mu(B(w, s))}{s}\, ds - \frac{\delta}{r}\cdot \frac{2}{\pi}\int_0^r \frac{\mu(B(w, s))}{s}\, ds + 1 + 2K\log r + \log r \\
&\le \frac{2}{\pi}\int_0^r \frac{\mu(B(w, s))}{s}\, ds - \Bigl(\delta m r - (2K + 1)\log r - 1\Bigr).
\end{aligned}$$
Define $\tau(r) := \delta m r - (2K + 1)\log r - 1$. Because $\delta m > 0$ and $(\log r)/r \to 0$
as $r \to \infty$, we have $\tau(r) \to +\infty$. Fix $r_0 \ge 4$ large enough that
$$\tau := \tau(r_0) > 4M.$$
Then for **every** $w \in \mathbb{C}$:
$$\int_2^{r_0} \frac{n_\Gamma(w, s)}{s}\, ds \le \frac{2}{\pi}\int_0^{r_0} \frac{\mu(B(w, s))}{s}\, ds - \tau. \tag{10.4}$$

**Step 2 (Exact Fubini/Tonelli convolution over $D(z, R)$).**
Fix any $z \in \mathbb{C}$ and any radius $R > r_0$. Integrate both sides of (10.4) over
$w \in B(z, R)$ with respect to 2D Lebesgue measure $d\sigma(w)$. (Both integrands are nonnegative
and bounded on $B(z, R) \times (0, r_0)$, since $n_\Gamma(w, s) \le C(\eta, r_0)$ and
$\mu(B(w, s))/s \le M\pi s$, so all Fubini/Tonelli swaps are justified unconditionally.)

- **Left-hand side:** For $w \in B(z, R)$ and $s \in (2, r_0)$, every $\gamma \in \Gamma \cap B(w, s)$ lies in the **finite** set $F := \Gamma \cap B(z, R + r_0)$ (since $\Gamma$ is uniformly separated). Hence $n_\Gamma(w, s) = \sum_{\gamma \in F} \mathbf{1}_{B(\gamma, s)}(w)$ is a finite sum of indicator functions of open sets (no countable Tonelli needed), and exchanging the finite sum with the integral yields:
  $$\mathrm{LHS} := \int_{B(z, R)} \left(\int_2^{r_0} \frac{n_\Gamma(w, s)}{s}\, ds\right) d\sigma(w) = \int_2^{r_0} \frac{1}{s} \left(\sum_{\gamma \in F} \sigma\bigl(B(z, R) \cap B(\gamma, s)\bigr)\right) ds.$$
  Retain only those $\gamma \in \Gamma \cap B(z, R - r_0) \subseteq F$. For every such $\gamma$ and every
  $s \in (2, r_0)$, the triangle inequality gives $B(\gamma, s) \subseteq B(z, R)$, hence
  $\sigma(B(z, R) \cap B(\gamma, s)) = \sigma(B(\gamma, s)) = \pi s^2$. Therefore:
  $$\mathrm{LHS} \ge \int_2^{r_0} \frac{\pi s^2}{s}\, n_\Gamma(z, R - r_0)\, ds = \pi\, n_\Gamma(z, R - r_0) \int_2^{r_0} s\, ds = \frac{\pi}{2}(r_0^2 - 4)\, n_\Gamma(z, R - r_0). \tag{10.5}$$

- **Right-hand side:** Write $\mu(B(w, s)) = \int^-_{\zeta} \mathbf{1}_{\{\operatorname{dist} w \zeta < s\}}\, d\mu(\zeta)$. Because $\{(w, s, \zeta) \mid \operatorname{dist} w \zeta < s\}$ is open and $\mu$ is $\sigma$-finite, $(w, s) \mapsto \mu(B(w, s))$ is jointly measurable by `Measurable.lintegral_prod_right'`. By Tonelli's theorem (`lintegral_lintegral_swap` / `integral_integral_swap`):
  $$\int_{B(z, R)} \mu(B(w, s))\, d\sigma(w) = \int_{\mathbb{C}} \sigma\bigl(B(z, R) \cap B(\zeta, s)\bigr)\, d\mu(\zeta).$$
  The intersection $B(z, R) \cap B(\zeta, s)$ is empty unless $|\zeta - z| < R + s \le R + r_0$,
  and its area is always at most $\sigma(B(\zeta, s)) = \pi s^2$. Thus
  $$\int_{B(z, R)} \mu(B(w, s))\, d\sigma(w) \le \pi s^2\, \mu\bigl(B(z, R + r_0)\bigr).$$
  Integrating over $s \in (0, r_0)$, multiplying by $2/\pi$, and subtracting $\tau \sigma(B(z, R)) = \tau \pi R^2$:
  $$\mathrm{RHS} \le \frac{2}{\pi} \left(\int_0^{r_0} \pi s\, ds\right) \mu\bigl(B(z, R + r_0)\bigr) - \tau \pi R^2 = r_0^2\, \mu\bigl(B(z, R + r_0)\bigr) - \tau \pi R^2. \tag{10.6}$$

Combining (10.5) and (10.6) yields, for every $z \in \mathbb{C}$ and every $R > r_0$:
$$\frac{\pi}{2}(r_0^2 - 4)\, n_\Gamma(z, R - r_0) \le r_0^2\, \mu\bigl(B(z, R + r_0)\bigr) - \tau \pi R^2. \tag{10.7}$$

**Step 3 (Why $\tau > 4M$ gives the strict gap $D^+_\varphi(\Gamma) < 2/\pi$).**
The annulus $B(z, R + r_0) \setminus B(z, R - r_0)$ has Lebesgue area
$\pi\bigl((R + r_0)^2 - (R - r_0)^2\bigr) = 4\pi r_0 R$, so $\mu \le M\,\mathrm{vol}$ gives
$$\mu\bigl(B(z, R + r_0)\bigr) \le \mu\bigl(B(z, R - r_0)\bigr) + 4\pi M r_0 R.$$
Split $r_0^2 = (r_0^2 - 4) + 4$ and use the upper bound
$4\,\mu(B(z, R - r_0)) \le 4 M \pi (R - r_0)^2 \le 4 M \pi R^2$ in (10.7):
$$\begin{aligned}
\frac{\pi}{2}(r_0^2 - 4)\, n_\Gamma(z, R - r_0)
&\le (r_0^2 - 4)\, \mu\bigl(B(z, R - r_0)\bigr) + 4\, \mu\bigl(B(z, R - r_0)\bigr) + 4\pi M r_0^3 R - \tau \pi R^2 \\
&\le (r_0^2 - 4)\, \mu\bigl(B(z, R - r_0)\bigr) - (\tau - 4M)\pi R^2 + 4\pi M r_0^3 R.
\end{aligned}$$
Because $\tau - 4M > 0$, for every $R \ge R_1 := \max\!\bigl(r_0 + 1,\; \frac{8 M r_0^3}{\tau - 4M}\bigr)$
we have $4\pi M r_0^3 R \le \frac{\tau - 4M}{2}\pi R^2$, whence
$$(\tau - 4M)\pi R^2 - 4\pi M r_0^3 R \ge \frac{\tau - 4M}{2}\pi R^2 \ge \frac{\tau - 4M}{2 M}\, \mu\bigl(B(z, R - r_0)\bigr)$$
(using $\mu(B(z, R - r_0)) \le M \pi (R - r_0)^2 \le M \pi R^2$). Dividing both sides by the
strictly positive quantity $\frac{\pi}{2}(r_0^2 - 4)\, \mu(B(z, R - r_0))$ (noting $r_0 \ge 4 \implies r_0^2 - 4 \ge 12 > 0$
and $\mu(B(z, R - r_0)) \ge m \pi (R - r_0)^2 > 0$) gives, for every $R' := R - r_0 \ge R_1 - r_0$
and **every** $z \in \mathbb{C}$:
$$\frac{n_\Gamma(z, R')}{\mu(B(z, R'))} \le \frac{2}{\pi} - \frac{\tau - 4M}{\pi M (r_0^2 - 4)}.$$
Taking $\sup_{z \in \mathbb{C}}$ and then $\limsup_{R' \to \infty}$ yields
$$D^+_\varphi(\Gamma) \le \frac{2}{\pi} - \frac{\tau - 4M}{\pi M (r_0^2 - 4)} < \frac{2}{\pi} = \mathrm{criticalDensity}. \qquad \square$$
