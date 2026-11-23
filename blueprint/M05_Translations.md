# M05 — Growth-Normalized Translates $\varphi_\zeta$ and the Isometric Translation Operator $T_\zeta$

**Lean file:** [`BeurlingDensity/Translations.lean`](../BeurlingDensity/Translations.lean)  
**Paper reference:** J. Ortega-Cerdà & K. Seip, *Beurling-type density theorems for weighted $L^p$ spaces of entire functions*, J. Analyse Math. **75** (1998), §3 (pp. 250–251) and §4 (pp. 254–255).  
**Notebook items addressed:** **N-09** (corrected sign convention $\Delta_z\varphi_\zeta(z) = \Delta\varphi(z+\zeta)$ and $(T_\zeta f)(z) = e^{q(z,\zeta)} f(z+\zeta)$ so that $\Gamma - \zeta$ pairs with $\varphi_\zeta$ throughout §§4–7).

---

## 1. Dependencies

| Source | Exact Lean declaration(s) | Role in M05 |
|---|---|---|
| **M00 (`BeurlingDensity.Defs`)** | `BD.paperLap`, `BD.dbar`, `BD.IsSubharmonicWeight`, `BD.IsBoundedLapWeight`, `BD.fockNorm`, `BD.MemFock`, `BD.seqNorm`, `BD.phiKernel`, `BD.translateMeasure`, `BD.phiTrans` | Statement-level objects, translated Laplacian measure $\mu_\zeta$, growth-normalized potential $\varphi_\zeta$ |
| **M01 (`BeurlingDensity.Regularization`)** | `BD.paperLap_eq_boc_lap`, `BD.dbar_eq_boc_dbar`, `BD.isBoundedLapWeight_quadratic`, `BD.isBoundedLapWeight_add_quadratic` | Definitional bridges to `BOC`, quadratic weight witness |
| **`BOC` (`BerndtssonOrtegaCerda.*`)** | `BOC.lap`, `BOC.dbar`, `BOC.dz`, `BOC.cplx`, `BOC.dbar_dz_cplx`, `BOC.differentiableAt_iff_dbar_eq_zero`, `BOC.lap_comp_sub`, `BOC.lap_comp_normSq`, `BOC.integral_mul_lap`, `BOC.integral_comp_normSq_sub`, `BOC.kernel`, `BOC.lintegral_eq_lintegral_circle`, `BOC.integral_eq_integral_circleAverage`, `BOC.weyl_dbar` | Polar-coordinate integration, smooth regularization $L_\varepsilon = \frac{1}{2}\log(\|z - w\|^2 + \varepsilon^2)$ for fundamental solution identity, radial mollifier `BOC.kernel`, Wirtinger calculus |
| **Mathlib** | `MeasureTheory.Measure.map`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_add_measure`, `MeasureTheory.integral_smul_measure`, `MeasureTheory.Measure.ofMeasurable`, `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le` (compactly supported continuous density in $L^1$), `Complex.circleAverage`, `Real.log_le_sub_one_of_pos`, `BoundedContinuousFunction.arzela_ascoli`, `TendstoLocallyUniformly`, `eLpNorm_congr_norm_ae`, `eLpNorm_comp_measurePreserving`, `eLpNorm_of_not_aestronglyMeasurable` | Translation invariance of Lebesgue measure, Fubini/Tonelli, measure linearity, nonnegative $C^\infty_c$ density in $L^1_+$ & measure construction for weak limits, Arzelà–Ascoli compactness, exact `eLpNorm` semantics |

---

## 2. Sign Convention and Setup (NOTEBOOK N-09)

Recall from `BeurlingDensity/Defs.lean`:
- The paper's Laplacian is $\Delta = \partial^2 / \partial z \partial \bar{z} = \frac{1}{4}\Delta_{\mathrm{std}}$ (`BD.paperLap`), normalized so $\Delta(|z|^2) = 1$.
- The regularized logarithmic kernel is
  $$
  K_0(z, w) := \mathrm{phiKernel}(z, w) = \log\left|1 - \frac{z}{w}\right| + \mathbf{1}_{|w| \ge 1}\operatorname{Re}\!\left(\frac{z}{w} + \frac{1}{2}\left(\frac{z}{w}\right)^2\right).
  $$
- For $\zeta \in \mathbb{C}$, the translated measure is the pushforward
  $$
  \mu_\zeta := \mathrm{translateMeasure}\,\mu\,\zeta = (w \mapsto w - \zeta)_*\mu,
  $$
  so that for every Borel set $E \subseteq \mathbb{C}$ and every nonnegative Borel (or $\mu_\zeta$-integrable) function $g$,
  $$
  \mu_\zeta(E) = \mu(E + \zeta), \qquad \int_{\mathbb{C}} g(w)\,d\mu_\zeta(w) = \int_{\mathbb{C}} g(w - \zeta)\,d\mu(w).
  $$
  When $\mu = \Delta\varphi\,d\sigma$, the density of $\mu_\zeta$ is $w \mapsto \Delta\varphi(w + \zeta)$.
- The growth-normalized translated weight is
  $$
  \varphi_\zeta(z) := \mathrm{phiTrans}\,\mu\,\zeta\,z = \frac{2}{\pi}\int_{\mathbb{C}} K_0(z, w)\,d\mu_\zeta(w).
  $$

**Why this fixes NOTEBOOK N-09.** The printed paper (pp. 254–255) writes $\Delta\varphi(w - \zeta)$ in $\varphi_\zeta$ and $(T_\zeta f)(z) = e^{q(z,\zeta)} f(z - \zeta)$, which gives $|(T_\zeta f)(z)|e^{-\varphi_\zeta(z)} = |f(z - \zeta)|e^{-\varphi(z - \zeta)}$ and hence sends $\Gamma$ to $\Gamma + \zeta$, contradicting the paper's claim that $\Gamma - \zeta$ pairs with $\varphi_\zeta$. With $\Delta_z \varphi_\zeta(z) = \Delta\varphi(z + \zeta)$ and $(T_\zeta f)(z) = e^{q(z,\zeta)} f(z + \zeta)$, we have $z + \zeta \in \Gamma \iff z \in \Gamma - \zeta$, matching every usage in §§4–7 (including Lemma 3, Theorem 3, Proposition 4, and Lemma 8).

---

## 3. Basic Measure Bounds, Convergence, and Growth of $\varphi_\zeta$

### 3.1. Bounds on $\mu_\zeta$

Suppose `hφ : IsBoundedLapWeight φ μ m M`, so $0 < m \le M$ and $m\,\sigma(E) \le \mu(E) \le M\,\sigma(E)$ for every measurable $E \subseteq \mathbb{C}$ (writing $\sigma = \mathrm{volume}$ for 2D Lebesgue measure).

Since translation $w \mapsto w + \zeta$ preserves $\sigma$-measure:
1. For every measurable $E \subseteq \mathbb{C}$,
   $$
   m\,\sigma(E) = m\,\sigma(E + \zeta) \le \mu(E + \zeta) = \mu_\zeta(E) \le M\,\sigma(E + \zeta) = M\,\sigma(E).
   $$
2. $\mu_\zeta$ is locally finite: $\mu_\zeta(B(z, 1)) \le M\,\pi < \infty$ for every $z \in \mathbb{C}$.
3. Every singleton has zero $\mu_\zeta$-measure: $\mu_\zeta(\{w_0\}) \le M\,\sigma(\{w_0\}) = 0$.

### 3.2. Absolute Integrability of $w \mapsto K_0(z, w)$ and Uniform Growth Bound

#### Theorem (`BD.phiTrans_growth`)

```lean
/-- Uniform growth bound `|φ_ζ(z)| ≤ C M (1 + |z|² log⁺ |z|)` (pp. 251, 254). -/
theorem phiTrans_growth {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ z : ℂ,
      |phiTrans μ ζ z| ≤ C * M * (1 + ‖z‖ ^ 2 * Real.log (max 1 ‖z‖)) := sorry
```

#### Detailed Proof (with Simultaneous Proof of Absolute Integrability)

Fix $\zeta, z \in \mathbb{C}$. We prove that $w \mapsto K_0(z, w)$ is $\mu_\zeta$-integrable (and $\sigma$-integrable) and satisfies the stated uniform bound with an **absolute** constant $C > 0$ independent of $\zeta, z, m, M$.

If $z = 0$, then $K_0(0, w) = \log 1 + 0 = 0$ for all $w \in \mathbb{C}$, so $\varphi_\zeta(0) = 0$ and the bound holds trivially since $C M > 0$. Assume $z \ne 0$.

Set $A := \max(1, |z|) \ge 1$ and $R_1 := 2 A \ge 2$, so that $R_1 \ge 2|z|$ and $R_1 \ge 2 > 1$. Since $\mu_\zeta \le M\,\sigma$ and $\{0, z\}$ is $\sigma$-null, it suffices to bound
$$
\int_{\mathbb{C}} |K_0(z, w)|\,d\sigma(w) = \int_{|w| \ge R_1} |K_0(z, w)|\,d\sigma(w) + \int_{|w| < R_1} |K_0(z, w)|\,d\sigma(w).
$$

**Region 1: Far field $|w| \ge R_1$.**  
Here $|w| \ge 2 > 1$ and $u := z/w$ satisfies $|u| \le |z|/R_1 \le 1/2$. On the open disc $|u| < 1$, the holomorphic principal logarithm has the convergent power series $\log(1 - u) = -\sum_{k=1}^\infty u^k/k$, whose real part is $\log|1 - u|$. Therefore
$$
K_0(z, w) = \operatorname{Re}\!\left(\log(1 - u) + u + \frac{1}{2}u^2\right) = -\operatorname{Re}\sum_{k=3}^\infty \frac{u^k}{k}.
$$
Since $|u| \le 1/2$,
$$
|K_0(z, w)| \le \sum_{k=3}^\infty \frac{|u|^k}{k} \le \frac{|u|^3}{3}\sum_{j=0}^\infty |u|^j = \frac{|u|^3}{3(1 - |u|)} \le \frac{2}{3}|u|^3 = \frac{2}{3}\frac{|z|^3}{|w|^3}.
$$
Integrating in polar coordinates (`BOC.lintegral_eq_lintegral_circle`):
$$
\int_{|w| \ge R_1} |K_0(z, w)|\,d\sigma(w)
\le \frac{2}{3}|z|^3 \cdot 2\pi \int_{R_1}^\infty \frac{r\,dr}{r^3}
= \frac{4\pi}{3}\frac{|z|^3}{R_1}
\le \frac{2\pi}{3}|z|^2 \le \frac{2\pi}{3} A^2,
$$
where we used $|z| \le R_1/2$.

**Region 2: Near field $|w| < R_1$.**  
For $w \notin \{0, z\}$ we have $\log|1 - z/w| = \log|w - z| - \log|w|$. Hence
$$
|K_0(z, w)| \le |\log|w - z|| + |\log|w|| + \mathbf{1}_{1 \le |w| < R_1}\left(\frac{|z|}{|w|} + \frac{|z|^2}{2|w|^2}\right).
$$
We integrate each of the three terms over $B(0, R_1)$:

1. *The $\log|w|$ term:* Split into $|w| < 1$ and $1 \le |w| < R_1$.
   - On $|w| < 1$: $\int_{|w| < 1} |\log|w||\,d\sigma(w) = 2\pi \int_0^1 (-r\log r)\,dr = \frac{\pi}{2}$.
   - On $1 \le |w| < R_1$: $0 \le \log|w| \le \log R_1 = \log 2 + \log A$, and the area of $B(0, R_1)$ is $\pi R_1^2 = 4\pi A^2$, so
     $$
     \int_{1 \le |w| < R_1} \log|w|\,d\sigma(w) \le 4\pi A^2(\log 2 + \log A).
     $$
2. *The $\log|w - z|$ term:* For $w \in B(0, R_1)$, $|w - z| \le R_1 + |z| \le 3A$. Split into $|w - z| < 1$ and $1 \le |w - z| \le 3A$:
   - On $B(z, 1)$: $\int_{|w - z| < 1} |\log|w - z||\,d\sigma(w) = \frac{\pi}{2}$.
   - On $B(0, R_1) \setminus B(z, 1)$: $0 \le \log|w - z| \le \log(3A) = \log 3 + \log A$, so the integral is at most $4\pi A^2(\log 3 + \log A)$.
3. *The polynomial subtraction term on $1 \le |w| < R_1$:* Integrating in polar coordinates:
   - $\int_{1 \le |w| < R_1} \frac{|z|}{|w|}\,d\sigma(w) = 2\pi |z|(R_1 - 1) \le 4\pi A^2$.
   - $\int_{1 \le |w| < R_1} \frac{|z|^2}{2|w|^2}\,d\sigma(w) = \pi |z|^2 \log R_1 \le \pi A^2(\log 2 + \log A)$.

**Combining Regions 1 and 2.**  
Summing all estimates gives
$$
\int_{\mathbb{C}} |K_0(z, w)|\,d\sigma(w) \le C_1 A^2(1 + \log A)
$$
for an explicit absolute constant $C_1$ (e.g., $C_1 = 20\pi$). Hence $w \mapsto K_0(z, w)$ is $\sigma$-integrable and therefore $\mu_\zeta$-integrable, with
$$
|\varphi_\zeta(z)| \le \frac{2}{\pi} M \int_{\mathbb{C}} |K_0(z, w)|\,d\sigma(w) \le \frac{2 C_1}{\pi} M\, A^2(1 + \log A).
$$

**Comparing $A^2(1 + \log A)$ with $1 + |z|^2 \log(\max(1, |z|))$.**  
Let $\Phi(z) := 1 + |z|^2 \log A$.
- If $|z| \le e$: then $A \le e$ and $\log A \le 1$, so $A^2(1 + \log A) \le 2 e^2 \le 2 e^2 \Phi(z)$.
- If $|z| > e$: then $A = |z|$ and $\log A > 1$, so $A^2(1 + \log A) \le 2 |z|^2 \log A \le 2 \Phi(z)$.

In both cases $A^2(1 + \log A) \le 2 e^2 \Phi(z)$, so taking $C := \frac{4 e^2 C_1}{\pi} > 0$ yields
$$
|\varphi_\zeta(z)| \le C M \bigl(1 + |z|^2 \log(\max(1, |z|))\bigr)
$$
for all $\zeta, z \in \mathbb{C}$. $\blacksquare$

---

## 4. Uniform Local Lipschitz Equicontinuity of $\{\varphi_\zeta\}$

#### Theorem (`BD.phiTrans_equicontinuous`)

```lean
/-- Uniform equicontinuity (Lipschitz bound on every disc `closedBall 0 R`) of the family
`{phiTrans μ ζ : ζ ∈ ℂ}`. -/
theorem phiTrans_equicontinuous {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ ζ : ℂ, ∀ z w : ℂ, z ∈ closedBall 0 R → w ∈ closedBall 0 R →
      |phiTrans μ ζ z - phiTrans μ ζ w| ≤ L * dist z w := sorry
```

#### Detailed Proof

Fix $R > 0$, $\zeta \in \mathbb{C}$, and $z, w \in \overline{B}(0, R)$. If $z = w$ the bound is trivial; assume $d := |z - w| > 0$ (note $d \le 2R$).

Set $R_2 := 2R + 2 \ge 2$, so that for all $u \in \overline{B}(0, R)$ and all $|\xi| \ge R_2$ we have $|u/\xi| \le R/(2R+2) < 1/2$ and $|\xi - u| \ge |\xi| - R \ge |\xi|/2$.

Since both $K_0(z, \cdot)$ and $K_0(w, \cdot)$ are $\mu_\zeta$-integrable and $\mu_\zeta \le M\,\sigma$,
$$
|\varphi_\zeta(z) - \varphi_\zeta(w)|
\le \frac{2M}{\pi}\left(
  \int_{|\xi| \ge R_2} |K_0(z, \xi) - K_0(w, \xi)|\,d\sigma(\xi)
  + \int_{|\xi| < R_2} |K_0(z, \xi) - K_0(w, \xi)|\,d\sigma(\xi)
\right).
$$

**Part 1: Far field $|\xi| \ge R_2$.**  
Fix $\xi$ with $|\xi| \ge R_2 > 1$. On the open disc $B(0, R_2/2) \supseteq \overline{B}(0, R)$, the function
$$
F_\xi(u) := \log\!\left(1 - \frac{u}{\xi}\right) + \frac{u}{\xi} + \frac{1}{2}\left(\frac{u}{\xi}\right)^2
$$
is holomorphic, satisfies $\operatorname{Re} F_\xi(u) = K_0(u, \xi)$, and has complex derivative
$$
F_\xi'(u) = -\frac{1}{\xi - u} + \frac{1}{\xi} + \frac{u}{\xi^2}
= \frac{-\xi^2 + \xi(\xi - u) + u(\xi - u)}{\xi^2(\xi - u)}
= -\frac{u^2}{\xi^2(\xi - u)}.
$$
For every $u \in \overline{B}(0, R)$ (which is convex and contains the segment $[w, z]$), $|u| \le R$ and $|\xi - u| \ge |\xi|/2$, so $|F_\xi'(u)| \le 2R^2/|\xi|^3$. By the mean value inequality along $[w, z]$,
$$
|K_0(z, \xi) - K_0(w, \xi)| \le |F_\xi(z) - F_\xi(w)| \le \frac{2R^2}{|\xi|^3}\,d.
$$
Integrating in polar coordinates over $|\xi| \ge R_2$:
$$
\int_{|\xi| \ge R_2} |K_0(z, \xi) - K_0(w, \xi)|\,d\sigma(\xi)
\le 2R^2 d \cdot 2\pi \int_{R_2}^\infty \frac{r\,dr}{r^3}
= \frac{4\pi R^2}{R_2}\,d \le 2\pi R\,d.
$$

**Part 2: Near field $|\xi| < R_2$.**  
For $\xi \notin \{0, z, w\}$, the singular term $-\log|\xi|$ cancels identically between $K_0(z, \xi)$ and $K_0(w, \xi)$:
$$
K_0(z, \xi) - K_0(w, \xi) = (\log|\xi - z| - \log|\xi - w|) + \mathbf{1}_{1 \le |\xi| < R_2}\operatorname{Re}\!\left(\frac{z - w}{\xi} + \frac{z^2 - w^2}{2\xi^2}\right).
$$
1. *Polynomial part:* For $1 \le |\xi| < R_2$ and $z, w \in \overline{B}(0, R)$,
   $$
   \left|\frac{z - w}{\xi} + \frac{(z - w)(z + w)}{2\xi^2}\right| \le d\left(1 + \frac{2R}{2}\right) = (1 + R)\,d,
   $$
   whose integral over $B(0, R_2)$ is at most $\pi R_2^2(1 + R)\,d$.
2. *Logarithmic potential difference:* We bound $J := \int_{B(0, R_2)} \bigl|\log|\xi - z| - \log|\xi - w|\bigr|\,d\sigma(\xi)$ by splitting $B(0, R_2)$ into $E_1 := B(0, R_2) \cap B(z, 2d)$ and $E_2 := B(0, R_2) \setminus B(z, 2d)$.
   - *On $E_1$ ($|\xi - z| < 2d$):* Writing $\log|\xi - z| - \log|\xi - w| = \log(|\xi - z|/d) - \log(|\xi - w|/d)$ and noting $B(z, 2d) \subseteq B(w, 3d)$,
     $$
     \int_{E_1} \bigl|\log|\xi - z| - \log|\xi - w|\bigr|\,d\sigma(\xi)
     \le \int_{B(z, 2d)} \left|\log\frac{|\xi - z|}{d}\right|\,d\sigma(\xi)
       + \int_{B(w, 3d)} \left|\log\frac{|\xi - w|}{d}\right|\,d\sigma(\xi).
     $$
     By polar coordinates and the substitution $r = d t$,
     $$
     \int_{B(z, 2d)} \left|\log\frac{|\xi - z|}{d}\right|\,d\sigma(\xi) = 2\pi d^2 \int_0^2 t|\log t|\,dt,
     \qquad
     \int_{B(w, 3d)} \left|\log\frac{|\xi - w|}{d}\right|\,d\sigma(\xi) = 2\pi d^2 \int_0^3 t|\log t|\,dt.
     $$
     Let $C_0 := 2\pi\left(\int_0^2 t|\log t|\,dt + \int_0^3 t|\log t|\,dt\right) < \infty$. Since $d \le 2R$, the integral over $E_1$ is at most $C_0 d^2 \le 2 R C_0\,d$.
   - *On $E_2$ ($|\xi - z| \ge 2d$ and $|\xi| < R_2$):* Recall the elementary inequality
     $$
     |\log a - \log b| \le \frac{|a - b|}{\min(a, b)} \qquad (a, b > 0),
     $$
     which follows immediately from $\log(1 + x) \le x$ for $x \ge 0$ (`Real.log_le_sub_one_of_pos`). Apply this with $a = |\xi - z|$ and $b = |\xi - w|$: we have $|a - b| \le |z - w| = d$, and $b \ge |\xi - z| - d \ge \frac{1}{2}|\xi - z|$, so $\min(a, b) \ge \frac{1}{2}|\xi - z|$. Hence
     $$
     \bigl|\log|\xi - z| - \log|\xi - w|\bigr| \le \frac{2d}{|\xi - z|}.
     $$
     Since $B(0, R_2) \subseteq B(z, R_2 + R)$, integrating in polar coordinates around $z$ yields
     $$
     \int_{E_2} \bigl|\log|\xi - z| - \log|\xi - w|\bigr|\,d\sigma(\xi)
     \le 2d \int_{B(z, R_2 + R)} \frac{d\sigma(\xi)}{|\xi - z|}
     = 2d \cdot 2\pi \int_0^{R_2 + R} \frac{r\,dr}{r}
     = 4\pi(R_2 + R)\,d.
     $$

Combining Parts 1 and 2 yields $|\varphi_\zeta(z) - \varphi_\zeta(w)| \le L\,d$ with
$$
L := \frac{2M}{\pi}\Bigl(2\pi R + \pi R_2^2(1 + R) + 2 R C_0 + 4\pi(R_2 + R)\Bigr) > 0,
$$
which depends only on $M$ and $R$ (independent of $\zeta$). $\blacksquare$

**Immediate consequence:** For every $\zeta \in \mathbb{C}$, $\varphi_\zeta$ is continuous on $\mathbb{C}$.

---

## 5. Distributional Laplacian: $\varphi_\zeta$ Is a Bounded-Laplacian Weight

#### Theorem (`BD.phiTrans_isBoundedLapWeight`)

```lean
/-- The translated potential `φ_ζ = phiTrans μ ζ` is a bounded-Laplacian weight with Laplacian
`translateMeasure μ ζ` and the same bounds `m, M`. -/
theorem phiTrans_isBoundedLapWeight {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    IsBoundedLapWeight (phiTrans μ ζ) (translateMeasure μ ζ) m M := sorry
```

#### Detailed Proof

We already proved in §3.1 and §4 that $\varphi_\zeta$ is continuous, $\mu_\zeta$ is locally finite, and $m\,\sigma \le \mu_\zeta \le M\,\sigma$. It remains to verify `IsSubharmonicWeight.laplacian_eq`: for every real-valued test function $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$,
$$
\int_{\mathbb{C}} \varphi_\zeta(z)\,\Delta\chi(z)\,d\sigma(z) = \int_{\mathbb{C}} \chi(w)\,d\mu_\zeta(w).
$$

**Step 1: Fubini's theorem.**  
Choose $R > 0$ such that $\operatorname{supp}\chi \subseteq \overline{B}(0, R)$, and set $K_\chi := \sup_{z \in \overline{B}(0, R)} |\Delta\chi(z)| < \infty$. From the uniform near/far estimates of §3.2,
$$
\sup_{z \in \overline{B}(0, R)} \int_{\mathbb{C}} |K_0(z, w)|\,d\mu_\zeta(w) \le C_1 M (1 + R)^2(1 + \log(1 + R)) < \infty.
$$
Therefore $(z, w) \mapsto K_0(z, w)\,\Delta\chi(z)$ is integrable on $\mathbb{C} \times \mathbb{C}$ with respect to $\sigma \times \mu_\zeta$:
$$
\int_{\mathbb{C}} \int_{\mathbb{C}} |K_0(z, w)\,\Delta\chi(z)|\,d\mu_\zeta(w)\,d\sigma(z)
\le K_\chi \cdot \pi R^2 \cdot C_1 M (1 + R)^2(1 + \log(1 + R)) < \infty.
$$
By Fubini's theorem (`MeasureTheory.integral_integral_swap`),
$$
\int_{\mathbb{C}} \varphi_\zeta(z)\,\Delta\chi(z)\,d\sigma(z)
= \int_{\mathbb{C}} \left(\frac{2}{\pi}\int_{\mathbb{C}} K_0(z, w)\,\Delta\chi(z)\,d\sigma(z)\right) d\mu_\zeta(w).
$$

**Step 2: Evaluation of the inner integral for $w \ne 0$.**  
Since $\mu_\zeta(\{0\}) = 0$, it suffices to show that for every fixed $w \ne 0$,
$$
\frac{2}{\pi}\int_{\mathbb{C}} K_0(z, w)\,\Delta\chi(z)\,d\sigma(z) = \chi(w).
$$
For fixed $w \ne 0$ and $z \ne w$, split
$$
K_0(z, w) = \log|z - w| + h_w(z), \qquad h_w(z) := -\log|w| + \mathbf{1}_{|w| \ge 1}\operatorname{Re}\!\left(\frac{z}{w} + \frac{z^2}{2w^2}\right).
$$
1. *The harmonic polynomial $h_w$:* Because $h_w$ is the real part of a quadratic polynomial in $z$, $h_w \in C^\infty(\mathbb{C}, \mathbb{R})$ satisfies $\Delta h_w \equiv 0$. Two integrations by parts (or Green's identity on a large disc containing $\operatorname{supp}\chi$, via `BOC.Calculus.Wirtinger`) yield
   $$
   \int_{\mathbb{C}} h_w(z)\,\Delta\chi(z)\,d\sigma(z) = \int_{\mathbb{C}} \Delta h_w(z)\,\chi(z)\,d\sigma(z) = 0.
   $$
2. *Fundamental solution identity for $\log|z - w|$ (via smooth regularization $L_\varepsilon$ — zero boundary terms):* We show
   $$
   \frac{2}{\pi}\int_{\mathbb{C}} \log|z - w|\,\Delta\chi(z)\,d\sigma(z) = \chi(w).
   $$
   For $\varepsilon > 0$, define the smooth function $L_\varepsilon(z) := \frac{1}{2}\log(|z - w|^2 + \varepsilon^2) \in C^\infty(\mathbb{C}, \mathbb{R})$. By `BOC.lap_comp_sub` and `BOC.lap_comp_normSq` (`BerndtssonOrtegaCerda/Calculus/Wirtinger.lean`),
   $$
   \mathrm{paperLap}\,L_\varepsilon(z) = \frac{\varepsilon^2}{2(|z - w|^2 + \varepsilon^2)^2}.
   $$
   Since $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$, `BOC.integral_mul_lap` yields
   $$
   \int_{\mathbb{C}} L_\varepsilon(z)\,\Delta\chi(z)\,d\sigma(z)
   = \int_{\mathbb{C}} \chi(z)\,\frac{\varepsilon^2}{2(|z - w|^2 + \varepsilon^2)^2}\,d\sigma(z)
   = \int_{\mathbb{C}} \chi(w + \varepsilon u)\,\frac{1}{2(|u|^2 + 1)^2}\,d\sigma(u),
   $$
   after the change of variables $z = w + \varepsilon u$ (Jacobian $\varepsilon^2$). As $\varepsilon \downarrow 0$:
   - On the LHS, $L_\varepsilon(z) \to \log|z - w|$ for all $z \ne w$, and for $0 < \varepsilon \le 1$ on $\operatorname{supp}\chi \subseteq B(w, R')$ we have $|L_\varepsilon(z)| \le |\log|z - w|| + \frac{1}{2}\log(R'^2 + 1) \in L^1(B(w, R'))$, so DCT gives $\int_{\mathbb{C}} L_\varepsilon\,\Delta\chi \to \int_{\mathbb{C}} \log|z - w|\,\Delta\chi$.
   - On the RHS, $\chi(w + \varepsilon u) \to \chi(w)$ boundedly by $\|\chi\|_\infty$, and $\int_{\mathbb{C}} \frac{d\sigma(u)}{2(|u|^2 + 1)^2} = \pi \int_0^\infty \frac{r\,dr}{(r^2 + 1)^2} = \frac{\pi}{2}$ (via `BOC.integral_comp_normSq_sub`), so DCT gives convergence to $\frac{\pi}{2}\chi(w)$.

   Multiplying by $\frac{2}{\pi}$ gives $\frac{2}{\pi}\int_{\mathbb{C}} K_0(z, w)\,\Delta\chi(z)\,d\sigma(z) = \chi(w)$ for all $w \ne 0$.

Substituting into Step 1 completes the proof of `phiTrans_isBoundedLapWeight`. $\blacksquare$

---

## 6. Harmonicity of $\varphi_\zeta(z) - \varphi(z + \zeta)$ and the Isometric Operator $T_\zeta$

### 6.1. Existence of the Entire Harmonic Conjugate $q$

#### Theorem (`BD.exists_translation_holo`)

```lean
/-- Existence of the isometric translation operator `(T_ζ f)(z) = e^{q(z)} f(z + ζ)` from `𝓕^p_φ`
onto `𝓕^p_{φ_ζ}`, mapping `Γ` to `Γ - ζ` (pp. 254–255, corrected sign, NOTEBOOK N-09). -/
theorem exists_translation_holo {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ) := sorry
```

#### Detailed Proof

Define $u : \mathbb{C} \to \mathbb{R}$ by $u(z) := \varphi_\zeta(z) - \varphi(z + \zeta)$.

**Step 1: $u$ is continuous and weakly harmonic on $\mathbb{C}$.**  
Both $\varphi_\zeta$ and $\varphi$ are continuous, so $u$ is continuous. Let $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$.
- By `phiTrans_isBoundedLapWeight`,
  $$
  \int_{\mathbb{C}} \varphi_\zeta(z)\,\Delta\chi(z)\,d\sigma(z)
  = \int_{\mathbb{C}} \chi(w)\,d\mu_\zeta(w)
  = \int_{\mathbb{C}} \chi(w - \zeta)\,d\mu(w).
  $$
- By translation invariance of Lebesgue measure ($w = z + \zeta$) and translation invariance of `paperLap`,
  $$
  \int_{\mathbb{C}} \varphi(z + \zeta)\,\Delta\chi(z)\,d\sigma(z)
  = \int_{\mathbb{C}} \varphi(w)\,\Delta\bigl(v \mapsto \chi(v - \zeta)\bigr)(w)\,d\sigma(w)
  = \int_{\mathbb{C}} \chi(w - \zeta)\,d\mu(w),
  $$
  where the last equality applies `hφ.subharmonic.laplacian_eq` to the smooth compactly supported test function $v \mapsto \chi(v - \zeta)$.

Subtracting the two identities yields
$$
\int_{\mathbb{C}} u(z)\,\Delta\chi(z)\,d\sigma(z) = 0 \qquad \forall\,\chi \in C^\infty_c(\mathbb{C}, \mathbb{R}).
$$

**Step 2: Weyl's lemma for weakly harmonic functions via radial mollification.**  
For every $\delta > 0$, use the vendored smooth radial probability bump $\eta_\delta := \mathrm{BOC.kernel}(\delta^2 / 4, \delta^2) \in C^\infty_c(B(0, \delta), \mathbb{R}_{\ge 0})$ (`BerndtssonOrtegaCerda/Potential/Radial.lean`, which already proves `contDiff_kernel`, `kernel_nonneg`, `kernel_eq_zero`, and `integral_kernel`). Define the mollification
$$
u_\delta(z) := (u * \eta_\delta)(z) = \int_{\mathbb{C}} u(w)\,\eta_\delta(z - w)\,d\sigma(w).
$$
1. *Smoothness and classical harmonicity of $u_\delta$:* Because $u$ is continuous and $\eta_\delta \in C^\infty_c$, differentiating under the integral sign shows $u_\delta \in C^\infty(\mathbb{C}, \mathbb{R})$ and
   $$
   \Delta u_\delta(z) = \int_{\mathbb{C}} u(w)\,\Delta_z\bigl(\eta_\delta(z - w)\bigr)\,d\sigma(w)
   = \int_{\mathbb{C}} u(w)\,\Delta_w\bigl(\eta_\delta(z - w)\bigr)\,d\sigma(w) = 0,
   $$
   since $\Delta$ commutes with reflection and translation, and $w \mapsto \eta_\delta(z - w) \in C^\infty_c(\mathbb{C}, \mathbb{R})$.
2. *Every smooth harmonic function $v \in C^\infty(\mathbb{C}, \mathbb{R})$ is the real part of an entire function:*  
   Let $g := 2\,\mathrm{BOC.dz}\,(\mathrm{BOC.cplx}\,v) : \mathbb{C} \to \mathbb{C}$, i.e., $g = \partial_x v - i\,\partial_y v$. By `BOC.dbar_dz_cplx`,
   $$
   \bar{\partial} g = 2\,\bar{\partial}(\partial_z v) = 2\,\Delta v = 0
   $$
   everywhere on $\mathbb{C}$. By `BOC.differentiableAt_iff_dbar_eq_zero`, $g$ is entire (`Differentiable ℂ g`). Define the radial line-integral primitive
   $$
   Q(z) := v(0) + \int_0^1 z\,g(t z)\,dt.
   $$
   Because $g$ is entire, differentiating under the integral sign (or using power-series / `DifferentiableOn.isExactOn_ball` on nested balls $B(0, n)$) shows $Q$ is entire and $Q'(z) = g(z)$ for all $z \in \mathbb{C}$. Now compare real gradients:
   $$
   \partial_x(\operatorname{Re} Q) = \operatorname{Re}(Q') = \operatorname{Re}(g) = \partial_x v,
   \qquad
   \partial_y(\operatorname{Re} Q) = \operatorname{Re}(i Q') = -\operatorname{Im}(g) = \partial_y v.
   $$
   Thus $D_{\mathbb{R}}(\operatorname{Re} Q - v) \equiv 0$ on the connected space $\mathbb{C}$, so $\operatorname{Re} Q(z) - v(z) = \operatorname{Re} Q(0) - v(0) = 0$, i.e., $\operatorname{Re} Q = v$ everywhere.
3. *Mean-value property and identity $u = u_1$:*  
   Applying Step 2.2 to $v = u_\delta$ yields an entire function $Q_\delta$ with $\operatorname{Re} Q_\delta = u_\delta$. By Cauchy's mean-value theorem for the entire function $Q_\delta$, for every $z \in \mathbb{C}$ and $r > 0$,
   $$
   \mathrm{circleAverage}\,u_\delta\,z\,r = \operatorname{Re}(\mathrm{circleAverage}\,Q_\delta\,z\,r) = \operatorname{Re}(Q_\delta(z)) = u_\delta(z).
   $$
   Integrating in polar coordinates against any other radial probability kernel $\eta_{\delta'}$ (`BOC.integral_eq_integral_circleAverage`):
   $$
   (u_\delta * \eta_{\delta'})(z)
   = \int_0^\infty 2\pi r\,\rho_{\delta'}(r)\,\mathrm{circleAverage}\,u_\delta\,z\,r\,dr
   = u_\delta(z)\int_{\mathbb{C}} \eta_{\delta'}\,d\sigma
   = u_\delta(z).
   $$
   By commutativity and associativity of convolution on $C(\mathbb{C}) \times C_c(\mathbb{C}) \times C_c(\mathbb{C})$ (Fubini on compact sets), for all $\delta > 0$:
   $$
   u_\delta = u_\delta * \eta_1 = u * (\eta_\delta * \eta_1) = u * (\eta_1 * \eta_\delta) = u_1 * \eta_\delta = u_1.
   $$
   On the other hand, since $u$ is continuous at $z$ and $\operatorname{supp}\eta_\delta \subseteq B(0, \delta)$ with $\eta_\delta \ge 0$ and $\int \eta_\delta = 1$, $u_\delta(z) \to u(z)$ as $\delta \downarrow 0$. Therefore $u(z) = u_1(z)$ for all $z \in \mathbb{C}$.

Setting $q := Q_1$ gives an entire function satisfying $\operatorname{Re} q(z) = u_1(z) = u(z) = \varphi_\zeta(z) - \varphi(z + \zeta)$ for all $z \in \mathbb{C}$. $\blacksquare$

### 6.2. Exact Isometry $T_\zeta$ and Translation Invariance of Sampling

#### Theorems (`BD.translation_isometry`, `BD.isSampling_translate_iff`)

```lean
/-- The translation operator `f ↦ (z ↦ exp (q z) * f (z + ζ))` is an isometry `𝓕^p_φ → 𝓕^p_{φ_ζ}`
preserving both `fockNorm` and `seqNorm` on `(· - ζ) '' Γ`. -/
theorem translation_isometry {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {ζ : ℂ} {q : ℂ → ℂ}
    (hq_diff : Differentiable ℂ q) (hq : ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ))
    (p : ℝ≥0∞) (Γ : Set ℂ) (f : ℂ → ℂ) :
    fockNorm (phiTrans μ ζ) p (fun z ↦ Complex.exp (q z) * f (z + ζ)) = fockNorm φ p f ∧
      seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) (fun z ↦ Complex.exp (q z) * f (z + ζ)) =
        seqNorm φ p Γ f ∧
      (MemFock (phiTrans μ ζ) p (fun z ↦ Complex.exp (q z) * f (z + ζ)) ↔ MemFock φ p f) := sorry

/-- Sampling is preserved with the exact same constant under translation `(Γ, φ) ↦ (Γ - ζ, φ_ζ)`. -/
theorem isSampling_translate_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) (p : ℝ≥0∞) (Γ : Set ℂ) (C : ℝ≥0) :
    (∀ f : ℂ → ℂ, MemFock φ p f →
      (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f ≤ fockNorm φ p f) ∧
        fockNorm φ p f ≤ C * seqNorm φ p Γ f) ↔
    (∀ g : ℂ → ℂ, MemFock (phiTrans μ ζ) p g →
      (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) g ≤
          fockNorm (phiTrans μ ζ) p g) ∧
        fockNorm (phiTrans μ ζ) p g ≤ C * seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) g) := sorry
```

#### Detailed Proof of `translation_isometry`

Write $(T_\zeta f)(z) := e^{q(z)} f(z + \zeta)$.

**Pointwise weighted modulus identity.** For every $z \in \mathbb{C}$, using $|e^{q(z)}| = e^{\operatorname{Re} q(z)}$ (`Complex.norm_exp`) and `hq`:
$$
|(T_\zeta f)(z)|\,e^{-\varphi_\zeta(z)}
= e^{\operatorname{Re} q(z)}\,|f(z + \zeta)|\,e^{-\varphi_\zeta(z)}
= e^{\varphi_\zeta(z) - \varphi(z + \zeta) - \varphi_\zeta(z)}\,|f(z + \zeta)|
= |f(z + \zeta)|\,e^{-\varphi(z + \zeta)}.
$$

1. **Equality of `fockNorm`:**
   - If $p = \infty$:
     $$
     \mathrm{fockNorm}\,\varphi_\zeta\,\infty\,(T_\zeta f)
     = \bigsqcup_{z \in \mathbb{C}} \mathrm{ofReal}\bigl(|f(z + \zeta)| e^{-\varphi(z + \zeta)}\bigr)
     = \bigsqcup_{w \in \mathbb{C}} \mathrm{ofReal}\bigl(|f(w)| e^{-\varphi(w)}\bigr)
     = \mathrm{fockNorm}\,\varphi\,\infty\,f,
     $$
     since $z \mapsto z + \zeta$ is a bijection $\mathbb{C} \simeq \mathbb{C}$.
   - If $p \ne \infty$: Under Mathlib `v4.36.0`, `eLpNorm g p volume` returns $\infty$ whenever `g` is not `AEStronglyMeasurable`. Split via `by_cases hf : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) volume`:
     - First note the exact equivalence (using `hφ.subharmonic.continuous`, continuity of `phiTrans μ ζ`, `hq_diff.continuous`, the nowhere-vanishing continuous factor $\exp(q(z) + \varphi(z + \zeta) - \varphi_\zeta(z))$ and its inverse, and the measure-preserving `MeasurableEquiv` $z \mapsto z + \zeta$):
       $$
       \mathrm{AEStronglyMeasurable}\bigl(z \mapsto (T_\zeta f)(z) e^{-\varphi_\zeta(z)}\bigr)
       \iff
       \mathrm{AEStronglyMeasurable}\bigl(z \mapsto f(z) e^{-\varphi(z)}\bigr).
       $$
     - In the `hf` branch, both weighted functions are `AEStronglyMeasurable`, so `eLpNorm_congr_norm_ae` (from the pointwise modulus identity) together with translation invariance of Lebesgue measure (`eLpNorm_comp_measurePreserving`) yields $\mathrm{fockNorm}\,\varphi_\zeta\,p\,(T_\zeta f) = \mathrm{fockNorm}\,\varphi\,p\,f$.
     - In the `¬ hf` branch, neither weighted function is `AEStronglyMeasurable`, so both sides equal $\infty$ by `eLpNorm_of_not_aestronglyMeasurable`.

2. **Equality of `seqNorm`:**  
   The translation $e(\gamma) := \gamma - \zeta$ defines a bijection $e : \Gamma \simeq (\cdot - \zeta)''\Gamma$ satisfying $e(\gamma) + \zeta = \gamma$. Hence for every $\gamma \in \Gamma$,
   $$
   |(T_\zeta f)(e(\gamma))|\,e^{-\varphi_\zeta(e(\gamma))} = |f(\gamma)|\,e^{-\varphi(\gamma)}.
   $$
   Reindexing along the equivalence $e$ (`Equiv.iSup_congr` when $p = \infty$, `Equiv.tsum_eq` when $p \ne \infty$) yields
   $$
   \mathrm{seqNorm}\,\varphi_\zeta\,p\,((\cdot - \zeta)''\Gamma)\,(T_\zeta f) = \mathrm{seqNorm}\,\varphi\,p\,\Gamma\,f.
   $$

3. **Equivalence of `MemFock`:**  
   Finiteness of `fockNorm` is equivalent by (1). For holomorphicity: if $f$ is entire, then $T_\zeta f = (z \mapsto e^{q(z)} f(z + \zeta))$ is entire because $q$ is entire (`hq_diff`). Conversely, if $g := T_\zeta f$ is entire, then $f(w) = e^{-q(w - \zeta)} g(w - \zeta)$ for all $w \in \mathbb{C}$ (since $e^{-q(w - \zeta)} e^{q(w - \zeta)} = 1$), so $f$ is entire. $\blacksquare$

#### Detailed Proof of `isSampling_translate_iff`

Apply `exists_translation_holo hφ ζ` to obtain an entire $q$ with $\operatorname{Re} q(z) = \varphi_\zeta(z) - \varphi(z + \zeta)$. Define $T_\zeta f(z) := e^{q(z)} f(z + \zeta)$ and its inverse $S_\zeta g(w) := e^{-q(w - \zeta)} g(w - \zeta)$. Clearly $T_\zeta(S_\zeta g) = g$ and $S_\zeta(T_\zeta f) = f$.
- ($\Rightarrow$): Given $g$ with `MemFock (phiTrans μ ζ) p g`, set $f := S_\zeta g$. Since $T_\zeta f = g$, `translation_isometry` gives `MemFock φ p f`, `fockNorm φ p f = fockNorm (phiTrans μ ζ) p g`, and `seqNorm φ p Γ f = seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) g`. Substituting into the sampling inequality for $f$ yields the exact same inequality for $g$.
- ($\Leftarrow$): Given $f$ with `MemFock φ p f`, apply the hypothesis to $g := T_\zeta f$ and rewrite via `translation_isometry`. $\blacksquare$

---

## 7. Exact Quadratic Normalization Identity: $(|w|^2)_0(z) = |z|^2$

#### Theorem (`BD.phiTrans_add_quadratic`)

```lean
/-- Quadratic normalization identity: `(μ + c·vol)_ζ` shifts `phiTrans` by `+ c |z|²` (used in
Proposition 4 and Lemma 8). -/
theorem phiTrans_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 ≤ c) (ζ z : ℂ) :
    phiTrans (μ + ENNReal.ofReal c • volume) ζ z = phiTrans μ ζ z + c * ‖z‖ ^ 2 := sorry
```

#### Detailed Proof

**Step 1: Reduction to the Lebesgue measure identity `phiTrans volume 0 z = ‖z‖ ^ 2`.**  
Because `Measure.map` preserves addition and scalar multiplication (`Measure.map_add`, `Measure.map_smul`) and Lebesgue measure is translation-invariant (`Measure.map (· - ζ) volume = volume`):
$$
\mathrm{translateMeasure}\bigl(\mu + \mathrm{ofReal}(c)\cdot\sigma\bigr)\,\zeta
= \mu_\zeta + \mathrm{ofReal}(c)\cdot\sigma.
$$
By §3.2, $w \mapsto K_0(z, w)$ is integrable with respect to both $\mu_\zeta$ and $\sigma$. By linearity of the Bochner integral in the measure (`MeasureTheory.integral_add_measure`, `MeasureTheory.integral_smul_measure`),
$$
\mathrm{phiTrans}\bigl(\mu + \mathrm{ofReal}(c)\cdot\sigma\bigr)\,\zeta\,z
= \mathrm{phiTrans}\,\mu\,\zeta\,z + c\cdot\left(\frac{2}{\pi}\int_{\mathbb{C}} K_0(z, w)\,d\sigma(w)\right).
$$
Thus it suffices to prove the exact identity
$$
\frac{2}{\pi}\int_{\mathbb{C}} K_0(z, w)\,d\sigma(w) = |z|^2 \qquad \forall\,z \in \mathbb{C}.
$$

**Step 2: Exact polar-coordinate evaluation of $\int_{\mathbb{C}} K_0(z, w)\,d\sigma(w)$.**  
If $z = 0$, then $K_0(0, w) = 0$ for all $w$ and both sides vanish. Assume $z \ne 0$ and write $a := |z| > 0$. Since $K_0(z, \cdot) \in L^1(\sigma)$, polar coordinates (`BOC.integral_eq_integral_circleAverage`) give
$$
\int_{\mathbb{C}} K_0(z, w)\,d\sigma(w)
= \int_0^\infty r \left(\int_0^{2\pi} K_0(z, r e^{i\theta})\,d\theta\right) dr.
$$
Fix any $r > 0$ with $r \ne a$ (the single value $r = a$ is a null set in $(0, \infty)$) and compute the angular integral
$$
A(r) := \int_0^{2\pi} K_0(z, r e^{i\theta})\,d\theta.
$$
1. *Vanishing of the polynomial subtraction term:* For $r \ge 1$,
   $$
   \int_0^{2\pi} \left(\frac{z}{r e^{i\theta}} + \frac{1}{2}\frac{z^2}{r^2 e^{2i\theta}}\right) d\theta
   = \frac{z}{r}\int_0^{2\pi} e^{-i\theta}\,d\theta + \frac{z^2}{2r^2}\int_0^{2\pi} e^{-2i\theta}\,d\theta = 0.
   $$
   Taking real parts, the polynomial term integrates to $0$ on every circle $|w| = r \ge 1$.
2. *Evaluation of $\int_0^{2\pi} \log|1 - z/(r e^{i\theta})|\,d\theta$ via the mean-value property:*
   - *Case $r > a$:* Set $\lambda := z/r$, so $|\lambda| = a/r < 1$. Since $\log|1 - \lambda e^{-i\theta}| = \log|1 - \bar{\lambda} e^{i\theta}|$, consider the holomorphic function $h(\xi) := \log(1 - \bar{\lambda}\xi)$ on the open disc $B(0, 1/|\lambda|) \supset \overline{B}(0, 1)$ (using the principal branch of $\log$, since $|1 - \bar{\lambda}\xi| \ge 1 - |\lambda| > 0$ on $\overline{B}(0, 1)$). By Cauchy's mean-value property,
     $$
     \int_0^{2\pi} \log|1 - \lambda e^{-i\theta}|\,d\theta
     = \operatorname{Re}\int_0^{2\pi} \log(1 - \bar{\lambda} e^{i\theta})\,d\theta
     = 2\pi\operatorname{Re} h(0) = 2\pi\log 1 = 0.
     $$
   - *Case $0 < r < a$:* Factor out $|z/(r e^{i\theta})| = a/r$:
     $$
     \log\left|1 - \frac{z}{r e^{i\theta}}\right| = \log\frac{a}{r} + \log\left|1 - \frac{r}{z} e^{i\theta}\right|.
     $$
     Here $|r/z| = r/a < 1$, so by the exact same mean-value argument applied to $\xi \mapsto \log(1 - (r/z)\xi)$ on $\overline{B}(0, 1)$, the second term integrates to $0$ over $[0, 2\pi]$. Hence
     $$
     A(r) = \int_0^{2\pi} \log\left|1 - \frac{z}{r e^{i\theta}}\right| d\theta = 2\pi \log\frac{a}{r} \qquad (0 < r < a).
     $$
3. *Radial integration:* Substituting $A(r) = 2\pi\log(a/r)\,\mathbf{1}_{(0, a)}(r)$ and changing variables $r = a t$:
   $$
   \int_{\mathbb{C}} K_0(z, w)\,d\sigma(w)
   = \int_0^a 2\pi r \log\!\left(\frac{a}{r}\right) dr
   = 2\pi a^2 \int_0^1 (-t\log t)\,dt.
   $$
   Since $\frac{d}{dt}\!\left(-\frac{t^2}{2}\log t + \frac{t^2}{4}\right) = -t\log t$ for $t > 0$ and $\lim_{t \downarrow 0} t^2\log t = 0$, the integral evaluates to $\int_0^1 (-t\log t)\,dt = \frac{1}{4}$. Therefore
   $$
   \int_{\mathbb{C}} K_0(z, w)\,d\sigma(w) = 2\pi a^2 \cdot \frac{1}{4} = \frac{\pi}{2}|z|^2,
   $$
   and multiplying by $\frac{2}{\pi}$ gives $\frac{2}{\pi}\int_{\mathbb{C}} K_0(z, w)\,d\sigma(w) = |z|^2$. $\blacksquare$

---

## 8. Arzelà–Ascoli Normality and Stability of `IsBoundedLapWeight`

### 8.1. Locally Uniform Limits Preserve `IsBoundedLapWeight`

#### Theorem (`BD.exists_isBoundedLapWeight_of_tendstoLocallyUniformly`)

```lean
/-- Any locally uniform limit of `phiTrans μ (a j)` is a bounded-Laplacian weight with the same
bounds `m, M`. -/
theorem exists_isBoundedLapWeight_of_tendstoLocallyUniformly {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {a : ℕ → ℂ} {ψ : ℂ → ℝ}
    (hψ : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ν : Measure ℂ, IsBoundedLapWeight ψ ν m M := sorry
```

#### Detailed Proof

Let $\varphi_j := \mathrm{phiTrans}\,\mu\,(a_j)$ and $\mu_j := \mathrm{translateMeasure}\,\mu\,(a_j)$. By `phiTrans_isBoundedLapWeight`, each pair $(\varphi_j, \mu_j)$ satisfies `IsBoundedLapWeight φ_j μ_j m M`.

**Step 1: Continuity of $\psi$.**  
Each $\varphi_j$ is continuous (§4) and $\varphi_j \to \psi$ locally uniformly on $\mathbb{C}$, hence $\psi$ is continuous (`TendstoLocallyUniformly.continuous`).

**Step 2: Defining the limit distribution $\Lambda$ and extending it to $L^1(\mathbb{C}, \sigma)$.**  
For every $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$, define
$$
\Lambda(\chi) := \int_{\mathbb{C}} \psi(z)\,\Delta\chi(z)\,d\sigma(z).
$$
Because $\operatorname{supp}\chi$ is compact, $\varphi_j \to \psi$ uniformly on $\operatorname{supp}\chi$, and $\Delta\chi$ is continuous with compact support, we obtain
$$
\Lambda(\chi) = \lim_{j \to \infty} \int_{\mathbb{C}} \varphi_j(z)\,\Delta\chi(z)\,d\sigma(z) = \lim_{j \to \infty} \int_{\mathbb{C}} \chi\,d\mu_j.
$$
Since $m\,\sigma \le \mu_j \le M\,\sigma$ for every $j$:
1. For every $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$,
   $$
   |\Lambda(\chi)| = \lim_{j \to \infty} \left|\int_{\mathbb{C}} \chi\,d\mu_j\right|
   \le \limsup_{j \to \infty} \int_{\mathbb{C}} |\chi|\,d\mu_j
   \le M \int_{\mathbb{C}} |\chi|\,d\sigma = M\,\|\chi\|_{L^1(\sigma)}.
   $$
2. For every nonnegative $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R}_{\ge 0})$,
   $$
   m\int_{\mathbb{C}} \chi\,d\sigma \le \Lambda(\chi) \le M\int_{\mathbb{C}} \chi\,d\sigma.
   $$

We explicitly verify that nonnegative $C^\infty_c(\mathbb{C}, \mathbb{R}_{\ge 0})$ functions are dense in $L^1_+(\mathbb{C}, \sigma)$ (and hence $C^\infty_c(\mathbb{C}, \mathbb{R})$ is dense in $L^1(\mathbb{C}, \sigma)$ by splitting $f = f^+ - f^-$): given $0 \le f \in L^1(\mathbb{C}, \sigma)$ and $\varepsilon > 0$, `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` gives $g \in C_c(\mathbb{C}, \mathbb{R})$ with $\|f - g\|_{L^1} < \varepsilon / 2$. Put $g^+ := \max(g, 0) \in C_c(\mathbb{C}, \mathbb{R}_{\ge 0})$; since $f \ge 0$, $|f - g^+| \le |f - g|$ pointwise, so $\|f - g^+\|_{L^1} < \varepsilon / 2$. Convolving $g^+$ with the vendored nonnegative smooth radial probability kernel $\eta_\delta := \mathrm{BOC.kernel}(\delta^2 / 4, \delta^2)$ gives $g^+ * \eta_\delta \in C^\infty_c(\mathbb{C}, \mathbb{R}_{\ge 0})$ supported in a fixed compact ball for $0 < \delta \le 1$ and converging uniformly (hence in $L^1$) to $g^+$ as $\delta \downarrow 0$. Therefore $\Lambda$ extends uniquely by continuity to a bounded linear functional $\overline{\Lambda} : L^1(\mathbb{C}, \sigma) \to \mathbb{R}$ satisfying:
- $|\overline{\Lambda}(f)| \le M\,\|f\|_{L^1(\sigma)}$ for all $f \in L^1(\mathbb{C}, \sigma)$;
- $m\int_{\mathbb{C}} f\,d\sigma \le \overline{\Lambda}(f) \le M\int_{\mathbb{C}} f\,d\sigma$ for all $0 \le f \in L^1(\mathbb{C}, \sigma)$;
- $\overline{\Lambda}(\chi) = \Lambda(\chi) = \int_{\mathbb{C}} \psi\,\Delta\chi\,d\sigma$ for all $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$.

**Step 3: Constructing the Borel measure $\nu$ directly from $\overline{\Lambda}$.**  
For every measurable set $E \subseteq \mathbb{C}$, define
$$
\nu(E) := \sup_{n \in \mathbb{N}} \mathrm{ofReal}\Bigl(\overline{\Lambda}\bigl(\mathbf{1}_{E \cap B(0, n)}\bigr)\Bigr) \in [0, \infty].
$$
Note that for every $n$, $E \cap B(0, n)$ has finite $\sigma$-measure, so $\mathbf{1}_{E \cap B(0, n)} \in L^1_+(\mathbb{C}, \sigma)$, and the sequence $n \mapsto \overline{\Lambda}(\mathbf{1}_{E \cap B(0, n)})$ is nondecreasing since $\mathbf{1}_{E \cap B(0, n+1)} - \mathbf{1}_{E \cap B(0, n)} \ge 0$. We verify the axioms of `Measure.ofMeasurable`:
1. $\nu(\emptyset) = 0$ since $\overline{\Lambda}(0) = 0$.
2. *Countable additivity:* Let $\{E_k\}_{k \in \mathbb{N}}$ be pairwise disjoint measurable sets with $E = \bigcup_k E_k$. For each fixed $n$, the partial sums $s_N := \sum_{k=0}^{N-1} \mathbf{1}_{E_k \cap B(0, n)}$ satisfy $0 \le s_N \le \mathbf{1}_{B(0, n)} \in L^1(\sigma)$ and $s_N \to \mathbf{1}_{E \cap B(0, n)}$ pointwise, hence $s_N \to \mathbf{1}_{E \cap B(0, n)}$ in $L^1(\sigma)$ by the dominated convergence theorem. By continuity and linearity of $\overline{\Lambda}$ on $L^1(\sigma)$,
   $$
   \overline{\Lambda}\bigl(\mathbf{1}_{E \cap B(0, n)}\bigr) = \sum_{k=0}^\infty \overline{\Lambda}\bigl(\mathbf{1}_{E_k \cap B(0, n)}\bigr).
   $$
   Passing to $\mathrm{ofReal}$ and taking $\sup_{n \in \mathbb{N}}$ (which commutes with $\sum_{k=0}^\infty$ for monotone sequences in $[0, \infty]$) yields $\nu(E) = \sum_{k=0}^\infty \nu(E_k)$.
3. *Exact measure bounds:* For every measurable $E$ and $n \in \mathbb{N}$,
   $$
   m\,\sigma(E \cap B(0, n)) \le \overline{\Lambda}\bigl(\mathbf{1}_{E \cap B(0, n)}\bigr) \le M\,\sigma(E \cap B(0, n)).
   $$
   Taking $\sup_{n \in \mathbb{N}}$ (using $\sigma(E) = \sup_n \sigma(E \cap B(0, n))$ by monotone continuity of $\sigma$) yields
   $$
   \mathrm{ofReal}(m)\,\sigma(E) \le \nu(E) \le \mathrm{ofReal}(M)\,\sigma(E)
   $$
   for all measurable $E \subseteq \mathbb{C}$. In particular $\nu$ is locally finite ($\nu(B(z, 1)) \le M\pi < \infty$).
4. *Distributional Laplacian identity:* Whenever $\sigma(E) < \infty$, $\mathbf{1}_{E \cap B(0, n)} \to \mathbf{1}_E$ in $L^1(\sigma)$, so $\nu(E) = \mathrm{ofReal}(\overline{\Lambda}(\mathbf{1}_E))$, i.e., $\int \mathbf{1}_E\,d\nu = \overline{\Lambda}(\mathbf{1}_E)$. By linearity, $\int s\,d\nu = \overline{\Lambda}(s)$ for every integrable simple function $s$. Since both $f \mapsto \int f\,d\nu$ and $\overline{\Lambda}$ are continuous linear functionals on $L^1(\mathbb{C}, \sigma)$ bounded by $M\|f\|_{L^1(\sigma)}$, and simple functions are dense in $L^1(\mathbb{C}, \sigma)$, we have $\int f\,d\nu = \overline{\Lambda}(f)$ for all $f \in L^1(\mathbb{C}, \sigma)$. In particular, for every $\chi \in C^\infty_c(\mathbb{C}, \mathbb{R})$,
   $$
   \int_{\mathbb{C}} \chi\,d\nu = \overline{\Lambda}(\chi) = \int_{\mathbb{C}} \psi(z)\,\Delta\chi(z)\,d\sigma(z).
   $$

Thus `IsBoundedLapWeight ψ ν m M` holds. $\blacksquare$

### 8.2. Arzelà–Ascoli Normality for $\{\varphi_{a_j}\}$

#### Theorem (`BD.exists_subseq_phiTrans_tendsto`)

```lean
/-- Normal-family compactness (Arzelà–Ascoli) for `{phiTrans μ (a j)}`: every sequence has a
subsequence converging locally uniformly to a weight `ψ` satisfying `IsBoundedLapWeight ψ ν m M`
for some `ν`. -/
theorem exists_subseq_phiTrans_tendsto {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (a : ℕ → ℂ) :
    ∃ (σ : ℕ → ℕ) (ψ : ℂ → ℝ) (ν : Measure ℂ), StrictMono σ ∧
      TendstoLocallyUniformly (fun j ↦ phiTrans μ (a (σ j))) ψ atTop ∧
      IsBoundedLapWeight ψ ν m M := sorry
```

#### Detailed Proof

For each integer $N \ge 1$, let $K_N := \overline{B}(0, N) \subseteq \mathbb{C}$, which is compact. Consider the sequence of continuous functions $f_j := \mathrm{phiTrans}\,\mu\,(a_j) \in C(\mathbb{C}, \mathbb{R})$.

1. **Uniform boundedness on $K_N$:** By `phiTrans_growth hφ`, for all $j \in \mathbb{N}$ and $z \in K_N$,
   $$
   |f_j(z)| \le C M \bigl(1 + N^2 \log N\bigr).
   $$
2. **Uniform equicontinuity on $K_N$:** By `phiTrans_equicontinuous hφ`, there exists $L_N > 0$ such that for all $j \in \mathbb{N}$ and $z, w \in K_N$,
   $$
   |f_j(z) - f_j(w)| \le L_N\,|z - w|.
   $$
3. **Arzelà–Ascoli extraction on each $K_N$:** Since $K_N$ is compact and each $f_j|_{K_N}$ takes values in the compact interval $[-B_N, B_N]$ ($B_N := C M (1 + N^2 \log N)$), the set $\{f_j|_{K_N} : j \in \mathbb{N}\}$ is pointwise precompact and equicontinuous in $C_b(K_N, \mathbb{R})$, hence precompact in the uniform metric by `BoundedContinuousFunction.arzela_ascoli`. Since $C_b(K_N, \mathbb{R})$ is a metric space, every sequence in a precompact set has a uniformly convergent subsequence.
4. **Cantor diagonal extraction:** Construct recursively strictly monotone maps $\sigma_N : \mathbb{N} \to \mathbb{N}$ and limits $\psi_N \in C(K_N, \mathbb{R})$ for $N \ge 1$ such that:
   - $\sigma_1$ is a strictly monotone subsequence along which $f_{\sigma_1(j)}|_{K_1} \to \psi_1$ uniformly on $K_1$;
   - for each $N \ge 1$, $\sigma_{N+1} = \sigma_N \circ \tau_{N+1}$ with $\tau_{N+1}$ strictly monotone, such that $f_{\sigma_{N+1}(j)}|_{K_{N+1}} \to \psi_{N+1}$ uniformly on $K_{N+1}$.

   By uniqueness of pointwise limits, $\psi_{N+1}|_{K_N} = \psi_N$ for all $N \ge 1$. Define $\psi : \mathbb{C} \to \mathbb{R}$ by $\psi(z) := \psi_N(z)$ for any $N \ge \max(1, \lceil|z|\rceil)$, and define the diagonal subsequence
   $$
   \sigma(k) := \sigma_{k+1}(k) \qquad (k \in \mathbb{N}).
   $$
   Since $\tau_{k+2}$ is strictly monotone, $\tau_{k+2}(k+1) \ge k + 1 > k$, whence
   $$
   \sigma(k+1) = \sigma_{k+2}(k+1) = \sigma_{k+1}(\tau_{k+2}(k+1)) > \sigma_{k+1}(k) = \sigma(k),
   $$
   so `StrictMono σ`. Moreover, for every fixed $N \ge 1$, the tail $\{\sigma(k) : k \ge N - 1\}$ is a subsequence of $\sigma_N$, so $f_{\sigma(k)} \to \psi_N = \psi|_{K_N}$ uniformly on $K_N$. Because every compact subset of $\mathbb{C}$ is contained in $K_N$ for some $N$, we have `TendstoLocallyUniformly (fun j ↦ phiTrans μ (a (σ j))) ψ atTop`.
5. **Bounded-Laplacian limit weight:** Applying `exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ` to the sequence $j \mapsto a(\sigma(j))$ yields $\nu : \mathrm{Measure}\,\mathbb{C}$ such that `IsBoundedLapWeight ψ ν m M`. $\blacksquare$
