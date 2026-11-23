# M09 — Interpolation Stability (Lemmas 5, 6, 7)

**Lean module:** [`BeurlingDensity/InterpStability.lean`](../BeurlingDensity/InterpStability.lean)
**Paper reference:** §6, Lemmas 5, 6, and 7 (pp. 260–262)
**Notebook entries:** N-18 (Lemma 5), N-19 (Lemma 6), N-20 (Lemma 7)

This module establishes the three stability properties of interpolating sequences needed for the
strict necessary density bound $D^+_\varphi(\Gamma) < 2/\pi$ in M10 and for general-$p$
interpolation sufficiency in M12:

1. **Lemma 5 (`BD.lemma5`)**: Any interpolating sequence $\Gamma$ for $\mathcal{F}^p_\varphi$
   ($1 \le p \le \infty$) becomes a *linear* interpolating sequence for
   $\mathcal{F}^{p'}_{\varphi + \varepsilon|z|^2}$ simultaneously for *all* $1 \le p' \le \infty$
   and all $0 < \varepsilon \le 1$, with linear operator norm $\le K/\varepsilon$ (explicit exponent
   $\alpha = 1$).
2. **Lemma 6 (`BD.lemma6`)**: Repaired *nonlinear* perturbation stability directly in
   $\mathcal{F}^p_\varphi$ (without linearity or $+\varepsilon|z|^2$ weight enlargement), using the
   complex local perturbation estimate from M02 to match both modulus and phase in a Neumann
   iteration. This resolves both the broken phase-matching argument in the paper's proof of Lemma 6
   and the $\delta$-versus-$\varepsilon$ dependency gap in §6 (NOTEBOOK N-19).
3. **Lemma 7 (`BD.lemma7_function_uniform`, `BD.lemma7`)**: Adding a point $\gamma$ at distance
   $\ge \delta$ from $\Gamma$ produces a single-point peak function vanishing on $\Gamma$ with norm
   $O(\varepsilon^{-1/2})$ in $\mathcal{F}^p_{\varphi + \varepsilon|z-\gamma|^2}$ uniformly over all
   uniformly separated interpolating sequences with bounded separation and interpolation constant,
   and makes $\Gamma \cup \{\gamma\}$ interpolating with constant $O(\varepsilon^{-3/2})$ for
   $0 < \varepsilon \le 1$.

---

## 1. Dependencies

### Project (`BD.*`)

| Declaration | Source module | Import path | Role in M09 |
|---|---|---|---|
| `IsBoundedLapWeight`, `MemFock`, `fockNorm`, `seqNorm`, `IsInterpolating`, `interpConst`, `IsLinearInterpolatingWith`, `IsSeparated` | M00 (`Defs.lean`) | Direct | Core definitions in statements and proofs |
| `isBoundedLapWeight_of_contDiff`, `isBoundedLapWeight_add_quadratic`, `exists_smooth_mollification`, `fockNorm_le_of_abs_sub_le`, `seqNorm_le_of_abs_sub_le`, `isInterpolating_iff_of_abs_sub_le` | M01 (`Regularization.lean`) | Transitive (via M02, M03) | Smooth mollification for `lemma6`; quadratic weight bounds for `lemma7` |
| `exists_local_pointwise_bound` | M02 (`LocalEstimates.lean`) | Direct | $\Gamma'$-uniform discrete Plancherel–Pólya on disjoint balls in `lemma7_function_uniform` |
| `lemma1_pointwise` | M02 (`LocalEstimates.lean`) | Direct | Pointwise bound on Lagrange functions (`lemma5`) and on $f_1(\gamma)$ (`lemma7`) |
| `exists_local_complex_perturbation` | M02 (`LocalEstimates.lean`) | Direct | Local holomorphic $h_\gamma$ and complex error bound $\|f(w) - f(\gamma)e^{h_\gamma(w)}\| e^{-\psi(w)}$ (`lemma6`) |
| `fock_tsum_memFock` | M02 (`LocalEstimates.lean`) | Direct | Absolute series convergence and norm bound in $\mathcal{F}^p_\psi$ for Neumann series (`lemma6`) |
| `exists_uniform_peak` | M03 (`BergmanAndDbar.lean`) | Direct | Uniform single-point peak function $g \in \mathcal{F}^p_\varphi$ (`lemma7_function_uniform`) |
| `interpConst_lt_top` | M04 (`BasicNecessary.lean`) | Direct | Finiteness of $M_\Gamma$ for any interpolating sequence (`lemma5`, `lemma6`, `lemma7`) |
| `prop3` | M04 (`BasicNecessary.lean`) | Direct | Uniform separation $\eta > 0$ of any interpolating sequence (`lemma5`, `lemma6`, `lemma7`) |

### Mathlib

| Declaration / API | Role in M09 |
|---|---|
| `MeasureTheory.lintegral_tsum` | Tonelli's theorem for nonnegative countable sums in `lemma5` and overlap counting in `lemma6` |
| `ENNReal.lintegral_mul_le_Lp_mul_Lq` | Discrete Hölder inequality over counting measure in `lemma5` |
| `MeasureTheory.eLpNorm_add_le` / Minkowski inequality | Triangle inequality in $\mathcal{F}^p_\psi$ (`lemma7_function_uniform`, `lemma7`) |
| `differentiableOn_tsum_of_summable_norm` | Holomorphicity of $L(b)(z) = \sum_\gamma T_\gamma(z)$ on every `ball 0 R` in `lemma5` |
| `Real.add_one_le_exp` | Elementary inequality $t e^{-\varepsilon t^2} \le (2\varepsilon)^{-1/2} \le \varepsilon^{-1/2}$ in `lemma7_function_uniform` |
| Polar Gaussian integral $\int_{\mathbb{C}} e^{-\alpha |z|^2}\,d\sigma(z) = \pi/\alpha$ | Row/column Schur bounds in `lemma5` |
| `csInf_le`, `lt_csInf_iff` / `sInf_lt_iff` | Extracting finite witnesses from `interpConst` (`sInf`) |

---

## 2. Lemma 5 — Linear Interpolation on $\varphi + \varepsilon|z|^2$ for All $1 \le p' \le \infty$

### Verbatim Lean statement

```lean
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
```

### Detailed mathematical proof

**Remarks on N-18.** In the paper (p. 260), Lemma 5 is stated for arbitrary $\varepsilon > 0$ with
constant $K/\varepsilon^\alpha$, which is impossible as $\varepsilon \to \infty$ (the interpolation
constant of any nonempty sequence is bounded below by $C(M)^{-1} > 0$, whereas
$K/\varepsilon^\alpha \to 0$). Restricting to $0 < \varepsilon \le 1$ fixes this. Moreover, the
paper's two-step reduction ($p \to \infty \to p$) is unnecessary: a single explicit linear operator
works directly for *every* target exponent $1 \le p' \le \infty$ with explicit exponent $\alpha = 1$.

If $\Gamma = \emptyset$, the constant operator $L(b) \equiv 0$ witnesses
`IsLinearInterpolatingWith` for any $K > 0$ (e.g. $K = 1$). Assume henceforth $\Gamma \neq \emptyset$.

**Step 1 (Separation and Lagrange functions).**
By `prop3 hφ hp hI`, $\Gamma$ is uniformly separated: there exists $\eta > 0$ such that
$|a - b| \ge \eta$ for all distinct $a, b \in \Gamma$. In particular, the open discs
$D(\gamma, \eta/2)$ ($\gamma \in \Gamma$) are pairwise disjoint, and $\Gamma$ is countable (each
disc contains a point of $\mathbb{Q} + i\mathbb{Q}$).

By `interpConst_lt_top hφ hp hI`, `interpConst φ p Γ < ∞`. Fix a finite constant
$M_0 \in (0, \infty)$ strictly exceeding `interpConst φ p Γ` (for instance
$M_0 := (\mathrm{interpConst}\;\varphi\;p\;\Gamma).\mathrm{toReal} + 1$). By the definition of
`interpConst` as an infimum, for every $a : \mathbb{C} \to \mathbb{C}$ with
$\|a|\Gamma\|_{\varphi,p} < \infty$ there exists $f \in \mathcal{F}^p_\varphi$ with $f|\Gamma = a|\Gamma$
and $\|f\|_{\varphi,p} \le M_0 \|a|\Gamma\|_{\varphi,p}$.

For each $\gamma \in \Gamma$, apply this to the Kronecker datum
$a_\gamma(z) := \mathbf{1}_{\{z = \gamma\}}$. Its sequence norm in $\ell^p_\varphi(\Gamma)$ is
exactly $e^{-\varphi(\gamma)}$ for every $1 \le p \le \infty$. Hence there exists an entire
function $f_\gamma \in \mathcal{F}^p_\varphi$ such that
$$f_\gamma(\gamma) = 1, \qquad f_\gamma(\gamma') = 0 \quad (\forall \gamma' \in \Gamma \setminus \{\gamma\}), \qquad \|f_\gamma\|_{\varphi,p} \le M_0 e^{-\varphi(\gamma)}.$$
By `lemma1_pointwise M` (where $M > 0$ since $0 < m \le M$), there exists $C_1 = C_1(M) > 0$ such
that for every $\gamma \in \Gamma$ and every $z \in \mathbb{C}$,
$$|f_\gamma(z)| e^{-\varphi(z)} \le C_1 \|f_\gamma\|_{\varphi,p} \le C_1 M_0 e^{-\varphi(\gamma)},$$
that is,
$$|f_\gamma(z)| \le C_1 M_0\, e^{\varphi(z) - \varphi(\gamma)}. \tag{5.1}$$

**Step 2 (Definition of the linear operator $L$ and exact Gaussian weight identity).**
Fix any $1 \le p' \le \infty$ and $0 < \varepsilon \le 1$, and abbreviate
$$\psi_\varepsilon(z) := \varphi(z) + \varepsilon |z|^2.$$
For any $b : \mathbb{C} \to \mathbb{C}$ define
$$L(b)(z) := \sum_{\gamma \in \Gamma} T_\gamma(z), \qquad T_\gamma(z) := b(\gamma)\, f_\gamma(z)\, \exp\!\bigl(2\varepsilon(\bar{\gamma} z - |\gamma|^2)\bigr).$$
Using $|\exp(2\varepsilon(\bar{\gamma} z - |\gamma|^2))| = \exp(2\varepsilon \operatorname{Re}(\bar{\gamma} z) - 2\varepsilon|\gamma|^2)$
together with (5.1) and the exact algebraic identity
$$\bigl(\varphi(z) - \varphi(\gamma)\bigr) + \bigl(2\varepsilon \operatorname{Re}(\bar{\gamma} z) - 2\varepsilon |\gamma|^2\bigr) - \bigl(\varphi(z) + \varepsilon |z|^2\bigr) + \bigl(\varphi(\gamma) + \varepsilon |\gamma|^2\bigr) = -\varepsilon |z - \gamma|^2,$$
we obtain for every $z \in \mathbb{C}$ and every $\gamma \in \Gamma$:
$$|T_\gamma(z)|\, e^{-\psi_\varepsilon(z)} \le C_1 M_0\, \bigl(|b(\gamma)|\, e^{-\psi_\varepsilon(\gamma)}\bigr)\, e^{-\varepsilon |z - \gamma|^2}. \tag{5.2}$$

**Step 3 (Uniform Gaussian Schur bounds for $0 < \varepsilon \le 1$).**
Let $K_\varepsilon(z, \gamma) := e^{-\varepsilon |z - \gamma|^2}$.
1. *Column integral (in $z$, exact):* By translation invariance and polar coordinates, for every
   $\gamma \in \Gamma$,
   $$\int_{\mathbb{C}} K_\varepsilon(z, \gamma)\, d\sigma(z) = \int_{\mathbb{C}} e^{-\varepsilon |w|^2}\, d\sigma(w) = 2\pi \int_0^\infty r e^{-\varepsilon r^2}\, dr = \frac{\pi}{\varepsilon}. \tag{5.3}$$
2. *Row sum (in $\gamma$, uniform in $z$):* For any $z \in \mathbb{C}$, any $\gamma \in \Gamma$, and
   any $w \in D(\gamma, \eta/2)$, we have $|z - w| \le |z - \gamma| + \eta/2$, hence
   $|z - w|^2 \le 2|z - \gamma|^2 + \eta^2/2$, i.e.
   $$|z - \gamma|^2 \ge \frac{1}{2}|z - w|^2 - \frac{\eta^2}{4}.$$
   Since $0 < \varepsilon \le 1$, it follows that for all $w \in D(\gamma, \eta/2)$,
   $$e^{-\varepsilon |z - \gamma|^2} \le e^{\varepsilon \eta^2 / 4} e^{-\frac{\varepsilon}{2}|z - w|^2} \le e^{\eta^2 / 4} e^{-\frac{\varepsilon}{2}|z - w|^2}.$$
   Averaging over $D(\gamma, \eta/2)$ (area $\pi \eta^2 / 4$) and summing over the pairwise disjoint
   discs $D(\gamma, \eta/2)$ gives, for every $z \in \mathbb{C}$ and every $0 < \varepsilon \le 1$:
   $$\sum_{\gamma \in \Gamma} K_\varepsilon(z, \gamma) \le \frac{4 e^{\eta^2/4}}{\pi \eta^2} \sum_{\gamma \in \Gamma} \int_{D(\gamma, \eta/2)} e^{-\frac{\varepsilon}{2}|z - w|^2}\, d\sigma(w) \le \frac{4 e^{\eta^2/4}}{\pi \eta^2} \int_{\mathbb{C}} e^{-\frac{\varepsilon}{2}|z - w|^2}\, d\sigma(w) = \frac{C_2}{\varepsilon}, \tag{5.4}$$
   where $C_2 := \frac{8 e^{\eta^2 / 4}}{\eta^2}$ depends *only* on $\eta$.

**Step 4 (Norm estimate in $\mathcal{F}^{p'}_{\psi_\varepsilon}$ for all $1 \le p' \le \infty$).**
Assume $\|b|\Gamma\|_{\psi_\varepsilon, p'} < \infty$, and set
$B_\gamma := |b(\gamma)| e^{-\psi_\varepsilon(\gamma)}$.
First establish pointwise absolute summability of $\sum_{\gamma \in \Gamma} T_\gamma(z)$ (for every $z \in \mathbb{C}$, $B_\gamma \le \|b|\Gamma\|_{\psi_\varepsilon, p'} < \infty$ so $\sum_\gamma |T_\gamma(z)| \le C_1 M_0 e^{\psi_\varepsilon(z)} \|b|\Gamma\|_{\psi_\varepsilon, p'} \sum_\gamma K_\varepsilon(z, \gamma) < \infty$ by (5.2) and (5.4); in fact Step 5 shows uniform normal convergence on every `ball 0 R`). Then `norm_tsum_le_tsum_norm` and (5.2) give:
$$|L(b)(z)|\, e^{-\psi_\varepsilon(z)} \le \sum_{\gamma \in \Gamma} |T_\gamma(z)|\, e^{-\psi_\varepsilon(z)} \le C_1 M_0 \sum_{\gamma \in \Gamma} B_\gamma K_\varepsilon(z, \gamma). \tag{5.5}$$

- **Case $p' = \infty$:** Since $B_\gamma \le \|b|\Gamma\|_{\psi_\varepsilon, \infty}$ for all
  $\gamma \in \Gamma$, (5.4) and (5.5) immediately give for every $z \in \mathbb{C}$:
  $$|L(b)(z)|\, e^{-\psi_\varepsilon(z)} \le C_1 M_0 \|b|\Gamma\|_{\psi_\varepsilon, \infty} \sum_{\gamma \in \Gamma} K_\varepsilon(z, \gamma) \le \frac{C_1 M_0 C_2}{\varepsilon}\, \|b|\Gamma\|_{\psi_\varepsilon, \infty}.$$
  Taking the supremum over $z \in \mathbb{C}$ yields
  $\|L(b)\|_{\psi_\varepsilon, \infty} \le (C_1 M_0 C_2 / \varepsilon)\|b|\Gamma\|_{\psi_\varepsilon, \infty}$.

- **Case $1 \le p' < \infty$:** Let $r := p'.\mathrm{toReal} \in [1, \infty)$.
  When $r = 1$, $\bigl(\sum_\gamma B_\gamma K_\varepsilon(z, \gamma)\bigr)^r = \sum_\gamma B_\gamma^r K_\varepsilon(z, \gamma) = (C_2/\varepsilon)^{r-1} \sum_\gamma B_\gamma^r K_\varepsilon(z, \gamma)$.
  When $r > 1$, let $r' = r/(r-1)$ be its Hölder conjugate ($1/r + 1/r' = 1$). Factoring
  $B_\gamma K_\varepsilon(z, \gamma) = \bigl(B_\gamma K_\varepsilon(z, \gamma)^{1/r}\bigr) \cdot K_\varepsilon(z, \gamma)^{1/r'}$
  and applying Hölder's inequality over counting measure on $\Gamma$ (`ENNReal.lintegral_mul_le_Lp_mul_Lq`)
  together with (5.4) yields:
  $$\left(\sum_{\gamma \in \Gamma} B_\gamma K_\varepsilon(z, \gamma)\right)^r \le \left(\sum_{\gamma \in \Gamma} B_\gamma^r K_\varepsilon(z, \gamma)\right) \left(\sum_{\gamma \in \Gamma} K_\varepsilon(z, \gamma)\right)^{r - 1} \le \left(\frac{C_2}{\varepsilon}\right)^{r - 1} \sum_{\gamma \in \Gamma} B_\gamma^r K_\varepsilon(z, \gamma).$$
  Thus this inequality holds for *all* $1 \le r < \infty$. Integrating over $z \in \mathbb{C}$,
  applying Tonelli's theorem (`MeasureTheory.lintegral_tsum`), and substituting (5.3):
  $$\int_{\mathbb{C}} |L(b)(z)|^r e^{-r \psi_\varepsilon(z)}\, d\sigma(z) \le (C_1 M_0)^r \left(\frac{C_2}{\varepsilon}\right)^{r - 1} \sum_{\gamma \in \Gamma} B_\gamma^r \int_{\mathbb{C}} K_\varepsilon(z, \gamma)\, d\sigma(z) = (C_1 M_0)^r C_2^{r - 1} \pi\, \varepsilon^{-r} \sum_{\gamma \in \Gamma} B_\gamma^r.$$
  Taking $r$-th roots and observing that $C_2^{1 - 1/r} \pi^{1/r} \le \max(C_2, \pi)$ for all $r \ge 1$:
  $$\|L(b)\|_{\psi_\varepsilon, p'} \le \frac{C_1 M_0 \max(C_2, \pi)}{\varepsilon}\, \|b|\Gamma\|_{\psi_\varepsilon, p'}.$$

Setting $K := C_1 M_0 \max(C_2, \pi) > 0$, we obtain the uniform bound
$\|L(b)\|_{\psi_\varepsilon, p'} \le (K / \varepsilon) \|b|\Gamma\|_{\psi_\varepsilon, p'}$ for
**every** $1 \le p' \le \infty$ and **every** $0 < \varepsilon \le 1$, with $K$ independent of
both $p'$ and $\varepsilon$.

**Step 5 (Holomorphicity, interpolation, and linearity).**
Let $b$ satisfy $\|b|\Gamma\|_{\psi_\varepsilon, p'} < \infty$. Then every individual term satisfies
$B_\gamma = |b(\gamma)| e^{-\psi_\varepsilon(\gamma)} \le \|b|\Gamma\|_{\psi_\varepsilon, p'} < \infty$.
On any closed disc $\overline{D(0, R)}$, continuity of $\psi_\varepsilon$ yields a finite upper
bound $A_R := \sup_{|z| \le R} \psi_\varepsilon(z)$, and for all $|z| \le R$ we have
$|z - \gamma|^2 \ge \tfrac{1}{2}|\gamma|^2 - R^2$, whence by (5.2):
$$\sup_{|z| \le R} |T_\gamma(z)| \le C_1 M_0 e^{A_R + \varepsilon R^2} \|b|\Gamma\|_{\psi_\varepsilon, p'}\, e^{-\frac{\varepsilon}{2}|\gamma|^2}.$$
By the same disjoint-disc argument as (5.4) with $\varepsilon/2$ in place of $\varepsilon$,
$\sum_{\gamma \in \Gamma} e^{-\frac{\varepsilon}{2}|\gamma|^2} \le \frac{16 e^{\eta^2 / 4}}{\eta^2 \varepsilon} < \infty$.
Hence $\sum_{\gamma \in \Gamma} T_\gamma$ converges normally (uniformly and absolutely) on every
open disc `ball 0 R`. Since each $T_\gamma$ is entire, `differentiableOn_tsum_of_summable_norm`
directly gives `DifferentiableOn ℂ (L b) (ball 0 R)` for every $R > 0$, hence `Differentiable ℂ (L b)`. Combined
with Step 4 this gives $L(b) \in \mathcal{F}^{p'}_{\psi_\varepsilon}$.

At any $\gamma_0 \in \Gamma$, the series converges absolutely, $f_\gamma(\gamma_0) = 0$ for
$\gamma \neq \gamma_0$, and for $\gamma = \gamma_0$ we have
$f_{\gamma_0}(\gamma_0) = 1$ and $2\varepsilon(\bar{\gamma}_0 \gamma_0 - |\gamma_0|^2) = 0$, so
$L(b)(\gamma_0) = b(\gamma_0)$.

Finally, $L(b)$ depends only on $b|\Gamma$ by definition; and if $a, b$ both have finite
$\ell^{p'}_{\psi_\varepsilon}(\Gamma)$ norm, then for each $z \in \mathbb{C}$ the series defining
$L(a)(z)$ and $L(b)(z)$ are both absolutely summable, so termwise addition and scalar multiplication
give $L(a + b)(z) = L(a)(z) + L(b)(z)$ and $L(c \cdot a)(z) = c \cdot L(a)(z)$. This proves
`IsLinearInterpolatingWith`. $\square$

---

## 3. Lemma 6 — Repaired Nonlinear Perturbation Stability Directly in $\mathcal{F}^p_\varphi$

### Verbatim Lean statement

```lean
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
```

### Detailed mathematical proof

**Why the paper's proof fails and how we repair it (NOTEBOOK N-19).**
In the paper (pp. 261–262), Lemma 6 assumes $\Gamma$ is a *linear* interpolating sequence and tries
to adjust phases of $g = \sum a_n g_n$ by choosing unimodular $\lambda_n$ so that
$f_1 = \sum \lambda_n a_n g_n$ matches the phase of $a'_n$ at $\gamma'_n$. This fails because
$f_1(\gamma'_k) = \sum_n \lambda_n a_n g_n(\gamma'_k)$ mixes all terms. Worse, applying a linear
Lemma 6 to $\mathcal{F}^p_{\varphi + \varepsilon|z|^2}$ from Lemma 5 forces $\delta \cdot (K/\varepsilon^\alpha) < 1$,
i.e., $\delta = O(\varepsilon^\alpha) \to 0$ as $\varepsilon \to 0$, which breaks §6 when
$\varepsilon = 1/R^2$ is chosen against a fixed $\delta$.

We eliminate *both* defects simultaneously by working with the **complex local perturbation
estimate** `exists_local_complex_perturbation` (M02) directly in $\mathcal{F}^p_\varphi$: setting
$a(\gamma) := a'(e(\gamma)) e^{-h_\gamma(e(\gamma))}$ matches *both* modulus and phase at
$e(\gamma)$ identically, so the Neumann iteration works for any (nonlinear) interpolating sequence
directly in $\mathcal{F}^p_\varphi$, with $\delta$ completely independent of $\varepsilon$.

If $\Gamma = \emptyset$, take $\delta = 1$ and $C = 1$; `e : ∅ → ℂ` is vacuously injective,
`Set.range e = ∅` is trivially interpolating (with $f = 0$), and `interpConst φ p ∅ = 0 ≤ 1`.
Assume henceforth $\Gamma \neq \emptyset$.

**Step 1 (Smooth mollification and reduction to $C^\infty$ weight $\psi$).**
By `exists_smooth_mollification hφ (by positivity : (0 : ℝ) < 1)`, there exists
$\psi \in C^\infty(\mathbb{C})$ such that for all $z \in \mathbb{C}$,
$$m \le \Delta\psi(z) \le M, \qquad 0 \le \psi(z) - \varphi(z) \le M.$$
By `isBoundedLapWeight_of_contDiff`, $\psi$ satisfies `IsBoundedLapWeight ψ ν m M` with
$\nu = (\Delta\psi)\,\mathrm{vol}$. By `fockNorm_le_of_abs_sub_le`, `seqNorm_le_of_abs_sub_le`, and
`isInterpolating_iff_of_abs_sub_le`, for all $f, a : \mathbb{C} \to \mathbb{C}$ and every
$\Lambda \subseteq \mathbb{C}$:
$$e^{-M} \|f\|_{\varphi,p} \le \|f\|_{\psi,p} \le e^M \|f\|_{\varphi,p}, \qquad e^{-M} \|a|\Lambda\|_{\varphi,p} \le \|a|\Lambda\|_{\psi,p} \le e^M \|a|\Lambda\|_{\varphi,p},$$
and $\Gamma$ is interpolating for $\mathcal{F}^p_\psi$. Moreover, once Step 4 constructs for every
$a$ with $\|a|\Gamma'\|_{\psi, p} < \infty$ an explicit interpolant $f \in \mathcal{F}^p_\psi = \mathcal{F}^p_\varphi$
satisfying $\|f\|_{\psi, p} \le C_\psi \|a|\Gamma'\|_{\psi, p}$, transferring directly back to $\varphi$ yields
$$\|f\|_{\varphi,p} \le e^M \|f\|_{\psi,p} \le e^M C_\psi \|a|\Gamma'\|_{\psi,p} \le e^{2M} C_\psi \|a|\Gamma'\|_{\varphi,p},$$
which places $e^{2M} C_\psi$ directly in the `sInf` set defining `interpConst φ p Γ'` (via `csInf_le`,
giving `IsInterpolating φ p Γ'` and `interpConst φ p Γ' ≤ e^{2M} C_ψ` without any limit).
It therefore suffices to work with the smooth weight $\psi$.

Let $\eta > 0$ be the separation constant of $\Gamma$ from `prop3`, and let
$M_0 := (\mathrm{interpConst}\;\psi\;p\;\Gamma).\mathrm{toReal} + 1 \in (0, \infty)$ (finite by
`interpConst_lt_top`).

**Step 2 (Local holomorphic phases $h_\gamma$ and globalized complex perturbation bound).**
Since $\psi \in C^\infty(\mathbb{C})$ and $|\Delta\psi| \le M$, `exists_local_complex_perturbation M`
yields a constant $C_{\mathrm{loc}} = C_{\mathrm{loc}}(M) > 0$ and, for each $\gamma \in \Gamma$,
a function $h_\gamma : \mathbb{C} \to \mathbb{C}$ holomorphic on $B(\gamma, 2)$ such that:
1. $h_\gamma(\gamma) = 0$;
2. $|\psi(w) - \psi(\gamma) - \operatorname{Re} h_\gamma(w)| \le 96 M$ for all $w \in B(\gamma, 2)$;
3. for every $f$ holomorphic on $B(\gamma, 2)$ and every $w \in B(\gamma, 1/2)$,
   $$|f(w) - f(\gamma) e^{h_\gamma(w)}|\, e^{-\psi(w)} \le C_{\mathrm{loc}}\, |w - \gamma| \cdot N_{p,\gamma}(f), \tag{6.1}$$
   where
   $$N_{p,\gamma}(f) := \begin{cases} \sup_{\zeta \in B(\gamma, 2)} |f(\zeta)| e^{-\psi(\zeta)} & (p = \infty), \\ \left(\int_{B(\gamma, 2)} |f(\zeta)|^p e^{-p\psi(\zeta)}\, d\sigma(\zeta)\right)^{1/p} & (1 \le p < \infty). \end{cases}$$

Now let $0 < \delta \le \min(1/2, \eta/4)$ (to be shrunk further in Step 4), and let $e : \Gamma \to \mathbb{C}$
satisfy $|e(\gamma) - \gamma| < \delta$ for all $\gamma \in \Gamma$. Set $\Gamma' := \mathrm{range}(e)$.

- **Injectivity and separation of $\Gamma'$:** For distinct $\gamma_1, \gamma_2 \in \Gamma$,
  $$|e(\gamma_1) - e(\gamma_2)| \ge |\gamma_1 - \gamma_2| - |e(\gamma_1) - \gamma_1| - |e(\gamma_2) - \gamma_2| > \eta - 2\delta \ge \frac{\eta}{2} > 0.$$
  Hence $e : \Gamma \to \Gamma'$ is a bijection, and $\Gamma'$ is $(\eta/2)$-separated.
- **Globalized complex perturbation operator:** For any $f \in \mathcal{F}^p_\psi$, define the error
  sequence $E(f) : \mathbb{C} \to \mathbb{C}$ by
  $$E(f)(e(\gamma)) := f(e(\gamma)) - f(\gamma) e^{h_\gamma(e(\gamma))} \quad (\gamma \in \Gamma), \qquad E(f)(w) := 0 \quad (w \notin \Gamma').$$
  Since $|e(\gamma) - \gamma| < \delta \le 1/2$, (6.1) applies at $w = e(\gamma)$ for every
  $\gamma \in \Gamma$.
  - If $p = \infty$, then $N_{\infty,\gamma}(f) \le \|f\|_{\psi,\infty}$ for every $\gamma \in \Gamma$,
    so taking the supremum over $\gamma \in \Gamma$ gives
    $$\|E(f)|\Gamma'\|_{\psi,\infty} \le C_{\mathrm{loc}}\, \delta\, \|f\|_{\psi,\infty}.$$
  - If $1 \le p < \infty$ (with $r := p.\mathrm{toReal} \in [1, \infty)$), raising (6.1) to the
    $r$-th power and summing over $\gamma \in \Gamma$ yields
    $$\sum_{\gamma \in \Gamma} |E(f)(e(\gamma))|^r e^{-r\psi(e(\gamma))} \le (C_{\mathrm{loc}} \delta)^r \sum_{\gamma \in \Gamma} \int_{B(\gamma, 2)} |f(\zeta)|^r e^{-r\psi(\zeta)}\, d\sigma(\zeta).$$
    For any $\zeta \in \mathbb{C}$, if $\zeta \in B(\gamma, 2)$ then
    $B(\gamma, \eta/2) \subseteq B(\zeta, 2 + \eta/2)$. Since the discs $B(\gamma, \eta/2)$
    ($\gamma \in \Gamma$) are pairwise disjoint of area $\pi(\eta/2)^2$, comparing areas shows that
    at most
    $$N_{\mathrm{ov}} := \left\lfloor \left(\frac{2 + \eta/2}{\eta/2}\right)^2 \right\rfloor = \left\lfloor \left(1 + \frac{4}{\eta}\right)^2 \right\rfloor \ge 1$$
    discs $B(\gamma, 2)$ can contain $\zeta$. By Tonelli's theorem (`MeasureTheory.lintegral_tsum`),
    $$\sum_{\gamma \in \Gamma} \int_{B(\gamma, 2)} |f(\zeta)|^r e^{-r\psi(\zeta)}\, d\sigma(\zeta) \le N_{\mathrm{ov}} \int_{\mathbb{C}} |f(\zeta)|^r e^{-r\psi(\zeta)}\, d\sigma(\zeta) = N_{\mathrm{ov}}\, \|f\|_{\psi,p}^r.$$
    Taking $r$-th roots and using $N_{\mathrm{ov}}^{1/r} \le N_{\mathrm{ov}}$ (since $r \ge 1$):
    $$\|E(f)|\Gamma'\|_{\psi,p} \le C_{\mathrm{loc}} N_{\mathrm{ov}}\, \delta\, \|f\|_{\psi,p}.$$
  Setting $C_3 := C_{\mathrm{loc}} \cdot N_{\mathrm{ov}} > 0$ (independent of $p$, $e$, and $\delta$),
  we have for **all** $1 \le p \le \infty$ and all $f \in \mathcal{F}^p_\psi$:
  $$\|E(f)|\Gamma'\|_{\psi,p} \le C_3\, \delta\, \|f\|_{\psi,p}. \tag{6.2}$$

**Step 3 (One-step nonlinear contraction with exact modulus-and-phase transfer).**
Let $a' : \mathbb{C} \to \mathbb{C}$ satisfy $\|a'|\Gamma'\|_{\psi,p} < \infty$. Define the pulled-back
datum $a : \mathbb{C} \to \mathbb{C}$ on $\Gamma$ by
$$a(\gamma) := a'(e(\gamma))\, e^{-h_\gamma(e(\gamma))} \qquad (\gamma \in \Gamma)$$
(and $0$ outside $\Gamma$). For every $\gamma \in \Gamma$, since $e(\gamma) \in B(\gamma, 2)$,
property (2) of $h_\gamma$ gives
$$|a(\gamma)|\, e^{-\psi(\gamma)} = |a'(e(\gamma))|\, e^{-\psi(e(\gamma))} \cdot \exp\!\bigl(\psi(e(\gamma)) - \psi(\gamma) - \operatorname{Re} h_\gamma(e(\gamma))\bigr) \le e^{96 M}\, |a'(e(\gamma))|\, e^{-\psi(e(\gamma))}.$$
Since $e : \Gamma \to \Gamma'$ is a bijection, this yields for all $1 \le p \le \infty$:
$$\|a|\Gamma\|_{\psi,p} \le e^{96 M}\, \|a'|\Gamma'\|_{\psi,p} < \infty.$$
Because $\Gamma$ is interpolating for $\mathcal{F}^p_\psi$ with constant $< M_0$, there exists
$f \in \mathcal{F}^p_\psi$ such that $f(\gamma) = a(\gamma)$ for all $\gamma \in \Gamma$ and
$$\|f\|_{\psi,p} \le M_0\, \|a|\Gamma\|_{\psi,p} \le M_0 e^{96 M}\, \|a'|\Gamma'\|_{\psi,p}. \tag{6.3}$$
Now evaluate the residual $a' - f$ at every point $e(\gamma) \in \Gamma'$: by construction,
$$f(\gamma)\, e^{h_\gamma(e(\gamma))} = a(\gamma)\, e^{h_\gamma(e(\gamma))} = a'(e(\gamma))\, e^{-h_\gamma(e(\gamma))}\, e^{h_\gamma(e(\gamma))} = a'(e(\gamma)),$$
so **both modulus and phase match identically**, leaving
$$a'(e(\gamma)) - f(e(\gamma)) = -\bigl(f(e(\gamma)) - f(\gamma)\, e^{h_\gamma(e(\gamma))}\bigr) = -E(f)(e(\gamma)).$$
Combining (6.2) and (6.3), we obtain the one-step contraction:
$$\|(a' - f)|\Gamma'\|_{\psi,p} = \|E(f)|\Gamma'\|_{\psi,p} \le \bigl(C_3 M_0 e^{96 M}\, \delta\bigr)\, \|a'|\Gamma'\|_{\psi,p}. \tag{6.4}$$

**Step 4 (Neumann iteration and series convergence).**
Fix
$$\delta := \min\!\left(\frac{1}{2},\; \frac{\eta}{4},\; \frac{1}{2 C_3 M_0 e^{96 M}}\right) > 0,$$
so that $C_3 M_0 e^{96 M} \delta \le \frac{1}{2}$. Notice $\delta$ depends only on
$(\varphi, M, p, \eta, M_0)$.

Given any $a' : \mathbb{C} \to \mathbb{C}$ with $\|a'|\Gamma'\|_{\psi,p} < \infty$, recursively
define sequences $(a'_k)_{k \ge 0}$ and $(f_k)_{k \ge 0}$ with $a'_0 := a'$ as follows: given
$a'_k$ with $\|a'_k|\Gamma'\|_{\psi,p} < \infty$, apply Step 3 to obtain $f_k \in \mathcal{F}^p_\psi$
satisfying
$$\|f_k\|_{\psi,p} \le M_0 e^{96 M}\, \|a'_k|\Gamma'\|_{\psi,p}, \qquad \|(a'_k - f_k)|\Gamma'\|_{\psi,p} \le \frac{1}{2}\, \|a'_k|\Gamma'\|_{\psi,p},$$
and set $a'_{k+1} := a'_k - f_k$. By induction on $k \in \mathbb{N}$:
1. $\|a'_k|\Gamma'\|_{\psi,p} \le 2^{-k} \|a'|\Gamma'\|_{\psi,p}$;
2. $\|f_k\|_{\psi,p} \le M_0 e^{96 M} 2^{-k} \|a'|\Gamma'\|_{\psi,p}$;
3. $a'_k(z) = a'(z) - \sum_{j=0}^{k-1} f_j(z)$ for all $z \in \mathbb{C}$.

Therefore
$$\sum_{k=0}^\infty \|f_k\|_{\psi,p} \le 2 M_0 e^{96 M}\, \|a'|\Gamma'\|_{\psi,p} < \infty.$$
By `fock_tsum_memFock` (M02), the series $f(z) := \sum_{k=0}^\infty f_k(z)$ defines an entire
function $f \in \mathcal{F}^p_\psi$ satisfying
$$\|f\|_{\psi,p} \le \sum_{k=0}^\infty \|f_k\|_{\psi,p} \le 2 M_0 e^{96 M}\, \|a'|\Gamma'\|_{\psi,p},$$
and the partial sums $S_N(z) := \sum_{k=0}^{N-1} f_k(z)$ converge locally uniformly (in particular
pointwise) to $f$. For every $\gamma' \in \Gamma'$,
$$|a'(\gamma') - S_N(\gamma')|\, e^{-\psi(\gamma')} = |a'_N(\gamma')|\, e^{-\psi(\gamma')} \le \|a'_N|\Gamma'\|_{\psi,p} \le 2^{-N} \|a'|\Gamma'\|_{\psi,p} \xrightarrow[N \to \infty]{} 0,$$
so $S_N(\gamma') \to a'(\gamma')$. By uniqueness of limits, $f(\gamma') = a'(\gamma')$ for all
$\gamma' \in \Gamma'$.

Thus `IsInterpolating ψ p Γ'` holds with `interpConst ψ p Γ' ≤ 2 M_0 e^{96 M}`. Transferring back
to $\varphi$ as in Step 1 gives `IsInterpolating φ p Γ'` and `interpConst φ p Γ' ≤ C` with
$C := 2 M_0 e^{98 M} > 0$. $\square$

---

## 4. Lemma 7 — Adding a Point in $\mathcal{F}^p_{\varphi + \varepsilon|z - \gamma|^2}$

### 4.1 Uniform single-point vanishing function (`lemma7_function_uniform`)

#### Verbatim Lean statement

```lean
/-- Uniform single-point vanishing function (proof of Lemma 7, p. 262): the constant `K` depends
only on `(φ, p, η, C₀, δ)`, uniformly across all `η`-separated sets `Γ'` with
`interpConst φ p Γ' ≤ C₀` and all `γ` at distance `≥ δ` from `Γ'`. -/
theorem lemma7_function_uniform {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (C₀ : ℝ≥0) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (Γ' : Set ℂ),
      (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → η ≤ dist a b) →
      interpConst φ p Γ' ≤ C₀ →
      ∀ (γ : ℂ), (∀ γ' ∈ Γ', δ ≤ dist γ γ') →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ f : ℂ → ℂ,
          MemFock (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p f ∧
          f γ = (Real.exp (φ γ) : ℂ) ∧
          (∀ γ' ∈ Γ', f γ' = 0) ∧
          fockNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p f ≤
            K * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := sorry
```

#### Detailed mathematical proof

**Step 1 (Uniform constants independent of $\Gamma'$, $\gamma$, and $\varepsilon$).**
1. By `exists_uniform_peak hφ hp` (M03), there exists $C_{\mathrm{pk}} > 0$ (depending only on
   $\varphi, p$) such that for every $\gamma \in \mathbb{C}$ there exists $g \in \mathcal{F}^p_\varphi$
   with $g(\gamma) = e^{\varphi(\gamma)}$ and $\|g\|_{\varphi,p} \le C_{\mathrm{pk}}$.
2. To obtain a discrete Plancherel–Pólya bound $\|g|\Gamma'\|_{\varphi,p} \le C_{\mathrm{PP}} \|g\|_{\varphi,p}$
   whose constant $C_{\mathrm{PP}}$ is **independent of $\Gamma'$** (note that `plancherel_polya_local`
   in M02 also quantifies `Γ` inside `∃ C` for $1 \le p < \infty$, or directly via `exists_local_pointwise_bound`): set
   $r_0 := \min(1, \eta/2) \in (0, 1]$ and invoke `exists_local_pointwise_bound M r_0` (M02). This
   yields $C_{\mathrm{pt}} = C_{\mathrm{pt}}(M, \eta) > 0$ such that for $1 \le p < \infty$, every
   $a \in \mathbb{C}$, and every entire $g$:
   $$|g(a)|\, e^{-\varphi(a)} \le C_{\mathrm{pt}}\, \|g e^{-\varphi}\|_{L^p(B(a, r_0))}.$$
   Since $\Gamma'$ is $\eta$-separated and $r_0 \le \eta/2$, the discs $B(\gamma', r_0)$
   ($\gamma' \in \Gamma'$) are pairwise disjoint. Raising to the power $r = p.\mathrm{toReal}$ and
   summing over $\gamma' \in \Gamma'$ gives:
   $$\sum_{\gamma' \in \Gamma'} |g(\gamma')|^r e^{-r\varphi(\gamma')} \le C_{\mathrm{pt}}^r \sum_{\gamma' \in \Gamma'} \int_{B(\gamma', r_0)} |g(w)|^r e^{-r\varphi(w)}\, d\sigma(w) \le C_{\mathrm{pt}}^r \int_{\mathbb{C}} |g(w)|^r e^{-r\varphi(w)}\, d\sigma(w),$$
   hence $\|g|\Gamma'\|_{\varphi,p} \le C_{\mathrm{pt}} \|g\|_{\varphi,p}$. For $p = \infty$,
   $\|g|\Gamma'\|_{\varphi,\infty} \le \|g\|_{\varphi,\infty}$ trivially. Thus with
   $C_{\mathrm{PP}} := \max(1, C_{\mathrm{pt}})$, we have $\|g|\Gamma'\|_{\varphi,p} \le C_{\mathrm{PP}} C_{\mathrm{pk}}$
   for all $1 \le p \le \infty$, uniformly across all $\eta$-separated $\Gamma'$.

**Step 2 (Interpolating $g(\gamma')/(\gamma' - \gamma)$ on $\Gamma'$).**
Fix $\Gamma'$, $\gamma$, and $0 < \varepsilon \le 1$ as in the statement, and pick $g \in \mathcal{F}^p_\varphi$
from Step 1 with $g(\gamma) = e^{\varphi(\gamma)}$ and $\|g\|_{\varphi,p} \le C_{\mathrm{pk}}$.
Define the datum
$$a(z) := \begin{cases} g(z) / (z - \gamma) & \text{if } z \neq \gamma, \\ 0 & \text{if } z = \gamma. \end{cases}$$
For every $\gamma' \in \Gamma'$, we have $|\gamma' - \gamma| \ge \delta > 0$, hence
$|a(\gamma')| \le \delta^{-1} |g(\gamma')|$. Therefore
$$\|a|\Gamma'\|_{\varphi,p} \le \delta^{-1} \|g|\Gamma'\|_{\varphi,p} \le \delta^{-1} C_{\mathrm{PP}} C_{\mathrm{pk}} < \infty.$$
Since `interpConst φ p Γ' ≤ C₀ < C₀ + 1`, by definition of `interpConst` there exists
$h \in \mathcal{F}^p_\varphi$ such that $h(\gamma') = a(\gamma') = g(\gamma')/(\gamma' - \gamma)$
for all $\gamma' \in \Gamma'$ and
$$\|h\|_{\varphi,p} \le (C_0 + 1)\|a|\Gamma'\|_{\varphi,p} \le (C_0 + 1) \delta^{-1} C_{\mathrm{PP}} C_{\mathrm{pk}} =: C_h.$$
(Note that using $C_0 + 1$ works uniformly even when $C_0 = 0$, i.e. $\Gamma' = \emptyset$.)

**Step 3 (Construction of $f$ and weighted norm estimate — correcting N-20).**
Set $\psi(z) := \varphi(z) + \varepsilon|z - \gamma|^2$, and define the entire function
$$f(z) := g(z) - (z - \gamma)\, h(z).$$
Immediate checks:
- $f(\gamma) = g(\gamma) - 0 = e^{\varphi(\gamma)}$;
- for every $\gamma' \in \Gamma'$, $f(\gamma') = g(\gamma') - (\gamma' - \gamma) \cdot \frac{g(\gamma')}{\gamma' - \gamma} = 0$.

For the norm in $\mathcal{F}^p_\psi$:
1. Since $\varepsilon |z - \gamma|^2 \ge 0$ and $0 < \varepsilon \le 1$ (so $1 \le \varepsilon^{-1/2}$):
   $$\|g\|_{\psi,p} \le \|g\|_{\varphi,p} \le C_{\mathrm{pk}} \le C_{\mathrm{pk}}\, \varepsilon^{-1/2}.$$
2. For any $t \ge 0$ and $\varepsilon > 0$, `Real.add_one_le_exp` applied to $2\varepsilon t^2 \ge 0$
   gives $2\varepsilon t^2 \le e^{2\varepsilon t^2}$. Taking square roots yields
   $\sqrt{2\varepsilon}\, t \le e^{\varepsilon t^2}$, hence
   $$t\, e^{-\varepsilon t^2} \le (2\varepsilon)^{-1/2} \le \varepsilon^{-1/2}. \tag{7.1}$$
   (Note: applying (7.1) pointwise *before* raising to the $p$-th power avoids the paper's missing
   factor $p$ in the exponent of $e^{-p\varepsilon|z-\gamma|^2}$, NOTEBOOK N-20.)
   Thus for every $z \in \mathbb{C}$,
   $$|(z - \gamma) h(z)|\, e^{-\psi(z)} = \bigl(|z - \gamma| e^{-\varepsilon |z - \gamma|^2}\bigr) \cdot |h(z)| e^{-\varphi(z)} \le \varepsilon^{-1/2}\, |h(z)| e^{-\varphi(z)},$$
   so $\|(\cdot - \gamma) h\|_{\psi,p} \le \varepsilon^{-1/2} \|h\|_{\varphi,p} \le C_h \varepsilon^{-1/2}$
   for every $1 \le p \le \infty$.

By the triangle inequality in $\mathcal{F}^p_\psi$,
$$\|f\|_{\psi,p} \le \|g\|_{\psi,p} + \|(\cdot - \gamma) h\|_{\psi,p} \le (C_{\mathrm{pk}} + C_h)\, \varepsilon^{-1/2}.$$
Setting $K := C_{\mathrm{pk}} + C_h > 0$ completes the proof. $\square$

---

### 4.2 Full interpolation with an added point (`lemma7`)

#### Verbatim Lean statement

```lean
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
```

#### Detailed mathematical proof

The paper's proof of Lemma 7 only constructs the single function $f_0$ of
`lemma7_function_uniform`; we complete the full interpolation statement (NOTEBOOK N-20) by combining
`lemma7_function_uniform` with `lemma5` via an exact harmonic-shift isometry.

**Step 1 (Uniform constants).**
- By `prop3 hφ hp hI`, $\Gamma$ is uniformly $\eta$-separated for some $\eta > 0$.
- By `interpConst_lt_top hφ hp hI`, `C₀ := (interpConst φ p Γ).toNNReal` satisfies
  `interpConst φ p Γ ≤ C₀` (since `interpConst φ p Γ < ∞`).
- Apply `lemma7_function_uniform hφ hp hη hδ C₀` to obtain $K_7 > 0$.
- Apply `lemma5 hφ hp hI` to obtain $K_5 > 0$ such that for all $0 < \varepsilon \le 1$, $\Gamma$ is
  linearly interpolating for $\mathcal{F}^p_{\varphi + \varepsilon|z|^2}$ with constant
  $\le K_5 / \varepsilon$.
- Apply `lemma1_pointwise (M + 1)` to obtain $C_1 = C_1(M + 1) > 0$.

**Step 2 (Exact harmonic-difference isometry from $\varphi + \varepsilon|z|^2$ to $\psi_{\gamma,\varepsilon}$).**
Fix $\gamma \in \mathbb{C}$ with $\operatorname{dist}(\gamma, \gamma') \ge \delta$ for all
$\gamma' \in \Gamma$, and fix $0 < \varepsilon \le 1$. Write
$$\psi_{\gamma,\varepsilon}(z) := \varphi(z) + \varepsilon|z - \gamma|^2, \qquad \tilde\psi_\varepsilon(z) := \varphi(z) + \varepsilon|z|^2.$$
Observe the exact identity
$$|z - \gamma|^2 - |z|^2 = -2\operatorname{Re}(\bar{\gamma} z) + |\gamma|^2 = \operatorname{Re}\bigl(-2\bar{\gamma} z + |\gamma|^2\bigr).$$
Therefore the nowhere-vanishing entire function
$$E_{\gamma,\varepsilon}(z) := \exp\!\bigl(\varepsilon(-2\bar{\gamma} z + |\gamma|^2)\bigr)$$
satisfies $|E_{\gamma,\varepsilon}(z)| = \exp(\psi_{\gamma,\varepsilon}(z) - \tilde\psi_\varepsilon(z))$
for all $z \in \mathbb{C}$. Consequently, multiplication by $E_{\gamma,\varepsilon}$ is an exact
isometry $\mathcal{F}^p_{\tilde\psi_\varepsilon} \to \mathcal{F}^p_{\psi_{\gamma,\varepsilon}}$
and $\ell^p_{\tilde\psi_\varepsilon}(\Lambda) \to \ell^p_{\psi_{\gamma,\varepsilon}}(\Lambda)$ for
every subset $\Lambda \subseteq \mathbb{C}$:
$$|E_{\gamma,\varepsilon}(z) F(z)|\, e^{-\psi_{\gamma,\varepsilon}(z)} = |F(z)|\, e^{-\tilde\psi_\varepsilon(z)}.$$
Conjugating the operator $L_\varepsilon$ from `lemma5` by $E_{\gamma,\varepsilon}$ yields, for any
datum $a$ with $\|a|\Gamma\|_{\psi_{\gamma,\varepsilon}, p} < \infty$, an entire function
$f_1 := E_{\gamma,\varepsilon} \cdot L_\varepsilon(E_{\gamma,\varepsilon}^{-1} a) \in \mathcal{F}^p_{\psi_{\gamma,\varepsilon}}$
such that $f_1(\gamma') = a(\gamma')$ for all $\gamma' \in \Gamma$ and
$$\|f_1\|_{\psi_{\gamma,\varepsilon}, p} \le \frac{K_5}{\varepsilon}\, \|a|\Gamma\|_{\psi_{\gamma,\varepsilon}, p},$$
with constant $K_5/\varepsilon$ **completely independent of $\gamma$**.

**Step 3 (Interpolating arbitrary data on $\Gamma \cup \{\gamma\}$).**
Let $a : \mathbb{C} \to \mathbb{C}$ satisfy $\|a | (\Gamma \cup \{\gamma\})\|_{\psi_{\gamma,\varepsilon}, p} < \infty$.
1. By `lemma7_function_uniform`, there exists $f_0 \in \mathcal{F}^p_{\psi_{\gamma,\varepsilon}}$ with
   $f_0(\gamma) = e^{\varphi(\gamma)}$, $f_0|\Gamma = 0$, and
   $\|f_0\|_{\psi_{\gamma,\varepsilon}, p} \le K_7 \varepsilon^{-1/2}$.
2. By Step 2, there exists $f_1 \in \mathcal{F}^p_{\psi_{\gamma,\varepsilon}}$ with $f_1|\Gamma = a|\Gamma$
   and
   $$\|f_1\|_{\psi_{\gamma,\varepsilon}, p} \le \frac{K_5}{\varepsilon}\, \|a|\Gamma\|_{\psi_{\gamma,\varepsilon}, p} \le \frac{K_5}{\varepsilon}\, \|a | (\Gamma \cup \{\gamma\})\|_{\psi_{\gamma,\varepsilon}, p}.$$
3. Define the entire function
   $$f(z) := f_1(z) + \bigl(a(\gamma) - f_1(\gamma)\bigr) e^{-\varphi(\gamma)}\, f_0(z).$$
   Check the interpolation conditions:
   - For $\gamma' \in \Gamma$: $f(\gamma') = f_1(\gamma') + 0 = a(\gamma')$.
   - At $\gamma$: $f(\gamma) = f_1(\gamma) + (a(\gamma) - f_1(\gamma)) e^{-\varphi(\gamma)} e^{\varphi(\gamma)} = a(\gamma)$.

**Step 4 (Norm bound $O(\varepsilon^{-3/2})$).**
Recall from Step 2 that $F_1 := E_{\gamma,\varepsilon}^{-1} f_1 = L_\varepsilon(E_{\gamma,\varepsilon}^{-1} a)$
lies in $\mathcal{F}^p_{\tilde\psi_\varepsilon}$ with exact norm $\|F_1\|_{\tilde\psi_\varepsilon, p} = \|f_1\|_{\psi_{\gamma,\varepsilon}, p}$
and pointwise identity $|F_1(z)| e^{-\tilde\psi_\varepsilon(z)} = |f_1(z)| e^{-\psi_{\gamma,\varepsilon}(z)}$.
By `isBoundedLapWeight_add_quadratic hφ hε.le` (M01), $\tilde\psi_\varepsilon = \varphi + \varepsilon|\cdot|^2$
satisfies `IsBoundedLapWeight` with upper bound $M + \varepsilon \le M + 1$ (weakening $M + \varepsilon$ to $M + 1$
in the `IsBoundedLapWeight` structure is immediate since $\varepsilon \le 1$). Applying `lemma1_pointwise (M + 1)`
directly to $F_1$ at $z = \gamma$ (where $\psi_{\gamma,\varepsilon}(\gamma) = \varphi(\gamma)$) avoids needing any
shifted-quadratic Laplacian lemma:
$$|f_1(\gamma)|\, e^{-\varphi(\gamma)} = |f_1(\gamma)|\, e^{-\psi_{\gamma,\varepsilon}(\gamma)} = |F_1(\gamma)|\, e^{-\tilde\psi_\varepsilon(\gamma)} \le C_1\, \|F_1\|_{\tilde\psi_\varepsilon, p} = C_1\, \|f_1\|_{\psi_{\gamma,\varepsilon}, p} \le \frac{C_1 K_5}{\varepsilon}\, \|a | (\Gamma \cup \{\gamma\})\|_{\psi_{\gamma,\varepsilon}, p}.$$
Moreover,
$$|a(\gamma)|\, e^{-\varphi(\gamma)} = |a(\gamma)|\, e^{-\psi_{\gamma,\varepsilon}(\gamma)} \le \|a | (\Gamma \cup \{\gamma\})\|_{\psi_{\gamma,\varepsilon}, p}.$$
By the triangle inequality in $\mathcal{F}^p_{\psi_{\gamma,\varepsilon}}$ and $0 < \varepsilon \le 1$
(which implies $\varepsilon^{-1} \le \varepsilon^{-3/2}$ and $\varepsilon^{-1/2} \le \varepsilon^{-3/2}$):
$$\begin{aligned}
\|f\|_{\psi_{\gamma,\varepsilon}, p}
&\le \|f_1\|_{\psi_{\gamma,\varepsilon}, p} + \bigl(|a(\gamma)| e^{-\varphi(\gamma)} + |f_1(\gamma)| e^{-\varphi(\gamma)}\bigr) \|f_0\|_{\psi_{\gamma,\varepsilon}, p} \\
&\le \left(\frac{K_5}{\varepsilon} + \left(1 + \frac{C_1 K_5}{\varepsilon}\right) \frac{K_7}{\varepsilon^{1/2}}\right) \|a | (\Gamma \cup \{\gamma\})\|_{\psi_{\gamma,\varepsilon}, p} \\
&\le \bigl(K_5 + (1 + C_1 K_5) K_7\bigr)\, \varepsilon^{-3/2}\, \|a | (\Gamma \cup \{\gamma\})\|_{\psi_{\gamma,\varepsilon}, p}.
\end{aligned}$$
Setting $K := K_5 + (1 + C_1 K_5) K_7 > 0$ gives both `IsInterpolating` and the `interpConst` upper
bound $K \varepsilon^{-3/2}$, uniformly in $\gamma$ and $\varepsilon \in (0, 1]$. $\square$
