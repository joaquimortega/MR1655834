# M11 — Strict Necessary Conditions for Sampling (Section 7, Lemma 8, Theorem 1 Necessity)

**Lean module:** [`BeurlingDensity/SamplingNecessity.lean`](../BeurlingDensity/SamplingNecessity.lean)
**Paper reference:** §7, Lemma 8 and proof of Theorem 1 necessity (p. 264)
**Notebook entries:** N-22 (restored Fock shift factor in Lemma 8), N-23 (closedness of $Y + \mathbb{C} e_{\gamma_0}$, multiplicity-$k$ division, and $\#\Lambda \ge 3$)

This module proves the strict necessity half of Theorem 1 for both $p = \infty$ and $1 \le p < \infty$:

1. **Lemma 8 (`BD.lemma8`)**: Sampling stability for $\mathcal{F}^\infty_\varphi$ under
   $\varphi \mapsto \varphi + \varepsilon|z|^2$ for small $\varepsilon > 0$, with the missing
   classical Fock shift factor $e^{-\varepsilon_j(2\bar{z}_j z + |z_j|^2)}$ restored (N-22).
2. **`BD.theorem1_top_necessity`**: Combining `prop2`, `lemma8`, and `corollary2` gives a uniformly
   separated subsequence $\Gamma' \subseteq \Gamma$ with $D^-_\varphi(\Gamma') > 2/\pi$.
3. **`BD.not_isSampling_and_isInterpolating`**: No sequence $\Gamma \subseteq \mathbb{C}$ is
   simultaneously sampling and interpolating for $\mathcal{F}^p_\varphi$ ($1 \le p \le \infty$).
4. **`BD.isSampling_diff_singleton`**: Removing any single point from a uniformly separated sampling
   sequence for $\mathcal{F}^p_\varphi$ ($1 \le p < \infty$) yields another sampling sequence (N-23).
5. **`BD.theorem1_necessity`**: Reducing $1 \le p < \infty$ sampling to $p = \infty$ sampling via
   `lemma3`, triple point removal, division by $(z - \lambda_1)(z - \lambda_2)(z - \lambda_3)$, and
   `theorem3`, then invoking `theorem1_top_necessity`.

---

## 1. Dependencies

### Project (`BD.*`)

| Declaration | Source module | Import path | Role in M11 |
|---|---|---|---|
| `IsBoundedLapWeight`, `MemFock`, `fockNorm`, `seqNorm`, `IsSampling`, `IsInterpolating`, `IsUniquenessSet`, `IsSeparated`, `IsFiniteUnionSeparated`, `lowerDensity`, `upperDensity`, `criticalDensity`, `phiTrans`, `WeakLimitSet` | M00 (`Defs.lean`) | Direct | Core definitions |
| `isBoundedLapWeight_add_quadratic`, `mul_lowerDensity_add_quadratic_le`, `lowerDensity_le_upperDensity` | M01 (`Regularization.lean`) | Transitive (via M02, M05, M08) | Quadratic weight bounds and density comparisons in `theorem1_top_necessity` and `not_isSampling_and_isInterpolating` |
| `lemma1_pointwise`, `fock_tsum_memFock`, `exists_subseq_tendstoLocallyUniformly_fock` | M02 (`LocalEstimates.lean`) | Direct | Montel compactness (`lemma8`), completeness of $\mathcal{F}^p_\varphi$ (`isSampling_diff_singleton`), $\Gamma = \emptyset$ check |
| `exists_uniform_peak` | M03 (`BergmanAndDbar.lean`) | Transitive (via M04, M06, M08) | Direct proof that $\Gamma = \emptyset$ is never sampling (`not_isSampling_and_isInterpolating`) |
| `prop1`, `prop2` | M04 (`BasicNecessary.lean`) | Direct | Finite union of separated sets and separated sampling subsequence (`theorem1_top_necessity`, `theorem1_necessity`) |
| `exists_translation_holo`, `exists_subseq_phiTrans_tendsto`, `exists_isBoundedLapWeight_of_tendstoLocallyUniformly` | M05 (`Translations.lean`) | Direct | Holomorphic translation factor $q_j$, Arzelà–Ascoli subsequence (`lemma8`), weight bounds on limit $\psi$ (`theorem1_necessity`) |
| `tendstoCompactwise_iff_fell`, `exists_subseq_tendstoCompactwise`, `isSeparated_of_tendstoCompactwise`, `lemma3`, `theorem3` | M06 (`CompactwiseLimits.lean`) | Direct | Compactwise extraction and Beurling uniqueness criterion (`lemma8`, `theorem1_necessity`) |
| `corollary2` | M08 (`NonstrictDensity.lean`) | Direct | $D^-_\varphi(\Gamma) \ge 2/\pi$ (`theorem1_top_necessity`, `not_isSampling_and_isInterpolating`, and $\#\Lambda \ge 3$ in `theorem1_necessity`) |
| `theorem2_necessity` | M10 (`InterpNecessity.lean`) | Direct | $D^+_\varphi(\Gamma) < 2/\pi$ for interpolating sequences (`not_isSampling_and_isInterpolating`) |

### Mathlib

| Declaration / API | Role in M11 |
|---|---|
| `Metric.infDist_pos_of_notMem_closure` | Elementary 5-line distance bound for $e_{\gamma_0} \notin Y$ in `isSampling_diff_singleton` (avoids Hahn–Banach and quotients completely) |
| `analyticOrderAt`, `analyticOrderAt_ne_top_of_isPreconnected` | Finite positive zero multiplicity $k \ge 1$ of $f$ at $\gamma_1$ (`isSampling_diff_singleton`) |
| `dslope`, `dslope_of_ne` | Iterated holomorphic division by $(z - \gamma_1)^k$ (`isSampling_diff_singleton`) and by $(z - \lambda_1)(z - \lambda_2)(z - \lambda_3)$ (`theorem1_necessity`) |
| `lp` / density of finitely supported sequences in $\ell^p$ ($1 \le p < \infty$) | Showing $\overline{\operatorname{span}}\{e_\gamma : \gamma \in \Gamma\} = \ell^p_\varphi(\Gamma)$ (`isSampling_diff_singleton`) |
| Polar integral $\int_{|z| \ge 2R} |z|^{-3p}\,d\sigma(z) < \infty$ ($p \ge 1$) | Membership of $f(z)/((z-\lambda_1)(z-\lambda_2)(z-\lambda_3))$ in $\mathcal{F}^p_\psi$ (`theorem1_necessity`) |

---

## 2. Lemma 8 — Stability of $\mathcal{F}^\infty_\varphi$-Sampling under $+\varepsilon|z|^2$

### Verbatim Lean statement

```lean
/-- **Lemma 8 (p. 264, NOTEBOOK N-22):** If `Γ` is a closed sampling sequence for `𝓕^∞_φ`, then
there exists `ε₀ > 0` such that `Γ` is sampling for `𝓕^∞_{φ + ε|z|²}` for all `0 < ε < ε₀`. -/
theorem lemma8 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsClosed Γ) (hS : IsSampling φ ∞ Γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsSampling (fun z ↦ φ z + ε * ‖z‖ ^ 2) ∞ Γ := sorry
```

### Detailed mathematical proof

Suppose for contradiction that no such $\varepsilon_0 > 0$ exists.

**Step 1 (Counterexample sequence and normalization).**
For each $j \in \mathbb{N}$, there exists $\varepsilon_j \in (0, (j + 1)^{-1})$ such that $\Gamma$ is
not sampling for $\mathcal{F}^\infty_{\psi_j}$, where $\psi_j(z) := \varphi(z) + \varepsilon_j |z|^2$.
In particular, the sampling inequality fails with constant $C = j + 1$, so there exists
$f_j \in \mathcal{F}^\infty_{\psi_j}$ satisfying
$$\|f_j\|_{\psi_j, \infty} > (j + 1)\, \|f_j | \Gamma\|_{\psi_j, \infty}.$$
Hence $0 < \|f_j\|_{\psi_j, \infty} < \infty$. Rescaling $f_j$ by $\|f_j\|_{\psi_j, \infty}^{-1}$,
we may assume:
$$\|f_j\|_{\psi_j, \infty} = 1, \qquad \|f_j | \Gamma\|_{\psi_j, \infty} < \frac{1}{j + 1}.$$
By definition of the supremum norm, for each $j$ there exists $z_j \in \mathbb{C}$ such that
$$|f_j(z_j)|\, e^{-\psi_j(z_j)} \ge \frac{1}{2}. \tag{8.1}$$

**Step 2 (Translation with the restored quadratic Fock shift factor, NOTEBOOK N-22).**
For each $j \in \mathbb{N}$, `exists_translation_holo hφ (z_j)` (M05) produces an entire function
$q_j : \mathbb{C} \to \mathbb{C}$ such that
$$\operatorname{Re} q_j(z) = \varphi_{z_j}(z) - \varphi(z + z_j) \qquad (\forall z \in \mathbb{C}),$$
where $\varphi_{z_j} := \mathrm{phiTrans}\;\mu\;z_j$. Define the translated entire function
$$g_j(z) := \exp\!\bigl(q_j(z) - \varepsilon_j(2\bar{z}_j z + |z_j|^2)\bigr)\, f_j(z + z_j). \tag{8.2}$$
The extra factor $\exp(-\varepsilon_j(2\bar{z}_j z + |z_j|^2))$ (omitted on p. 264 of the paper,
NOTEBOOK N-22) is crucial: using $|z + z_j|^2 = |z|^2 + 2\operatorname{Re}(\bar{z}_j z) + |z_j|^2$,
we obtain the exact pointwise weight identity for every $z \in \mathbb{C}$:
$$\begin{aligned}
|g_j(z)|\, e^{-(\varphi_{z_j}(z) + \varepsilon_j |z|^2)}
&= |f_j(z + z_j)|\, \exp\!\Bigl(\varphi_{z_j}(z) - \varphi(z + z_j) - \varepsilon_j\bigl(2\operatorname{Re}(\bar{z}_j z) + |z_j|^2\bigr) - \varphi_{z_j}(z) - \varepsilon_j |z|^2\Bigr) \\
&= |f_j(z + z_j)|\, \exp\!\bigl(-\varphi(z + z_j) - \varepsilon_j |z + z_j|^2\bigr) \\
&= |f_j(z + z_j)|\, e^{-\psi_j(z + z_j)}.
\end{aligned} \tag{8.3}$$
Writing $\tilde\varphi_j(z) := \varphi_{z_j}(z) + \varepsilon_j |z|^2$, identity (8.3) gives three
immediate properties:
1. $|g_j(z)| \le e^{\tilde\varphi_j(z)}$ for all $z \in \mathbb{C}$;
2. $|g_j(0)| e^{-\tilde\varphi_j(0)} = |f_j(z_j)| e^{-\psi_j(z_j)} \ge \frac{1}{2}$ by (8.1);
3. for every $w \in \Gamma - z_j$ (so $w + z_j \in \Gamma$),
   $|g_j(w)| e^{-\tilde\varphi_j(w)} = |f_j(w + z_j)| e^{-\psi_j(w + z_j)} < (j + 1)^{-1}$.

**Step 3 (Subsequence extraction and contradiction with Theorem 3).**
1. By `exists_subseq_phiTrans_tendsto hφ z` (M05), pass to a subsequence so that
   $\varphi_{z_j} \to \psi$ locally uniformly on $\mathbb{C}$ for a continuous weight $\psi$
   satisfying `IsBoundedLapWeight ψ ν m M`.
2. By `exists_subseq_tendstoCompactwise` (M06), pass to a further subsequence so that
   $\Gamma - z_j \rightharpoonup \Lambda$ compactwise for a closed set $\Lambda \subseteq \mathbb{C}$.
   By definition, $(\Lambda, \psi) \in W(\Gamma, \varphi) = \mathrm{WeakLimitSet}\;\mu\;\Gamma$.
3. Because $\varepsilon_j \to 0$, $\varepsilon_j |z|^2 \to 0$ uniformly on compact sets, so
   $\tilde\varphi_j = \varphi_{z_j} + \varepsilon_j |\cdot|^2 \to \psi$ locally uniformly on $\mathbb{C}$.
4. By Montel compactness (`exists_subseq_tendstoLocallyUniformly_fock`, M02) applied to $(g_j)$ with
   weights $(\tilde\varphi_j)$ and bound $C = 1$, pass to a final subsequence (re-indexed as $k \mapsto j_k$)
   so that $g_{j_k} \to g$ locally uniformly on $\mathbb{C}$, where $g$ is entire and satisfies
   $|g(z)| \le e^{\psi(z)}$ for all $z \in \mathbb{C}$, i.e. $g \in \mathcal{F}^\infty_\psi$.

Now evaluate $g$ at $0$ and on $\Lambda$:
- **Nonzero:** Passing to the limit at $z = 0$ gives
  $|g(0)| e^{-\psi(0)} = \lim_{k \to \infty} |g_{j_k}(0)| e^{-\tilde\varphi_{j_k}(0)} \ge \frac{1}{2} > 0$,
  so $g \neq 0$.
- **Vanishes on $\Lambda$:** Let $\lambda \in \Lambda$ and let $\delta > 0$ be arbitrary. By continuity of $z \mapsto |g(z)| e^{-\psi(z)}$ at $\lambda$, pick $r > 0$ such that $|z - \lambda| < r \implies \bigl||g(z)| e^{-\psi(z)} - |g(\lambda)| e^{-\psi(\lambda)}\bigr| < \delta/3$. Since $g_{j_k} \to g$ and $\tilde\varphi_{j_k} \to \psi$ uniformly on the compact disc $\overline{B}(\lambda, r)$, $(j_k + 1)^{-1} \to 0$, and $(\Gamma - z_{j_k}) \rightharpoonup \Lambda$ (`tendstoCompactwise_iff_fell`, M06), pick a single large $k$ such that:
  - $\bigl||g_{j_k}(w)| e^{-\tilde\varphi_{j_k}(w)} - |g(w)| e^{-\psi(w)}\bigr| < \delta/3$ for all $w \in \overline{B}(\lambda, r)$;
  - $(j_k + 1)^{-1} < \delta/3$;
  - there exists $w \in (\Gamma - z_{j_k}) \cap B(\lambda, r)$.
  By the triangle inequality, $|g(\lambda)| e^{-\psi(\lambda)} < \delta/3 + \delta/3 + \delta/3 = \delta$. Since $\delta > 0$ is arbitrary, $g(\lambda) = 0$.

Thus $g \in \mathcal{F}^\infty_\psi$ is a nonzero function vanishing on $\Lambda$, so $\Lambda$ is
not a set of uniqueness for $\mathcal{F}^\infty_\psi$. Since $\Gamma$ is closed and
$(\Lambda, \psi) \in W(\Gamma, \varphi)$, this contradicts `theorem3 hφ hΓ` (M06) applied to
`hS : IsSampling φ ∞ Γ`. *(Note: `hΓ : IsClosed Γ` is retained for paper fidelity and to match `theorem3`.)* $\square$

---

## 3. Theorem 1 Necessity for $p = \infty$ (`theorem1_top_necessity`)

### Verbatim Lean statement

```lean
/-- **Theorem 1, necessity for `p = ∞` (pp. 249, 264):** If `Γ` is sampling for `𝓕^∞_φ`, then `Γ`
contains a uniformly separated subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_top_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hS : IsSampling φ ∞ Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' := sorry
```

### Detailed mathematical proof

1. By `prop2 hφ (by simp) hS` (M04), there exists $\Gamma' \subseteq \Gamma$ such that
   `IsSeparated Γ'` (with separation $\eta > 0$) and `IsSampling φ ∞ Γ'`.
2. Every uniformly separated subset of $\mathbb{C}$ is closed (`IsClosed Γ'`): if $z \in \overline{\Gamma'}$ and $z \notin \Gamma'$, then $B(z, \eta/2) \cap \Gamma'$ contains at most one point (any two points in it have distance $< \eta$); if it is empty then $B(z, \eta/2)$ is disjoint from $\Gamma'$, and if it equals $\{a\}$ ($a \ne z$) then $B(z, \min(\eta/2, |z - a|))$ is an open neighborhood of $z$ disjoint from $\Gamma'$, contradicting $z \in \overline{\Gamma'}$ (or simply call `BOC.IsSeparated.isClosed`).
3. By `lemma8 hφ hΓ'_closed hS'`, there exists $\varepsilon_0 > 0$ such that for
   $\varepsilon := \varepsilon_0 / 2 \in (0, \varepsilon_0)$, $\Gamma'$ is sampling for
   $\mathcal{F}^\infty_{\varphi + \varepsilon|z|^2}$.
4. By `isBoundedLapWeight_add_quadratic hφ hε.le` (M01), $\varphi + \varepsilon|z|^2$ has
   `IsBoundedLapWeight` with measure $\mu_\varepsilon := \mu + \varepsilon\,\mathrm{vol}$ and bounds
   $(m + \varepsilon, M + \varepsilon)$.
5. Applying `corollary2` (M08) to $(\varphi + \varepsilon|z|^2, \mu_\varepsilon, \infty, \Gamma')$ gives
   $$\mathrm{criticalDensity} = \frac{2}{\pi} \le D^-_{\mu_\varepsilon}(\Gamma').$$
6. Applying `mul_lowerDensity_add_quadratic_le hφ hε.le Γ'` (M01) gives
   $$\left(1 + \frac{\varepsilon}{M}\right) \cdot \frac{2}{\pi} \le \left(1 + \frac{\varepsilon}{M}\right) D^-_{\mu_\varepsilon}(\Gamma') \le D^-_\mu(\Gamma').$$
   Since $\varepsilon > 0$ and $M > 0$, we have $1 + \varepsilon/M > 1$ (and $0 < \mathrm{criticalDensity} < \infty$),
   so $\mathrm{criticalDensity} < D^-_\mu(\Gamma')$. $\square$

---

## 4. Disjointness of Sampling and Interpolation (`not_isSampling_and_isInterpolating`)

### Verbatim Lean statement

```lean
/-- No sequence is simultaneously sampling and interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`)
(consequence of Corollary 2 and Theorem 2 necessity, p. 264). -/
theorem not_isSampling_and_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (Γ : Set ℂ) :
    ¬ (IsSampling φ p Γ ∧ IsInterpolating φ p Γ) := sorry
```

### Detailed mathematical proof

Suppose `hS : IsSampling φ p Γ` and `hI : IsInterpolating φ p Γ`.

- **Explicit check for the edge case $\Gamma = \emptyset$:** By `exists_uniform_peak hφ hp` (M03),
  there exists $f \in \mathcal{F}^p_\varphi$ with $f(0) = e^{\varphi(0)} > 0$. By
  `lemma1_pointwise M` (M02), $0 < 1 = |f(0)| e^{-\varphi(0)} \le C_1 \|f\|_{\varphi,p}$, so
  $\|f\|_{\varphi,p} > 0$, whereas $\|f|\emptyset\|_{\varphi,p} = 0$, contradicting
  $\|f\|_{\varphi,p} \le C \|f|\emptyset\|_{\varphi,p}$. Thus `IsSampling φ p ∅` is false.
- **General argument (which also covers $\Gamma = \emptyset$ via `corollary2`):**
  1. By `theorem2_necessity hφ hp hI` (M10), $\Gamma$ is uniformly separated (`IsSeparated Γ`) and
     `upperDensity μ Γ < criticalDensity`.
  2. By `corollary2 hφ hp hsep hS` (M08), `criticalDensity ≤ lowerDensity μ Γ`.
  3. By `lowerDensity_le_upperDensity μ Γ` (M01),
     $$\mathrm{criticalDensity} \le \mathrm{lowerDensity}\;\mu\;\Gamma \le \mathrm{upperDensity}\;\mu\;\Gamma < \mathrm{criticalDensity},$$
     a contradiction. $\square$

---

## 5. Point Removal for $1 \le p < \infty$ (`isSampling_diff_singleton`)

### Verbatim Lean statement

```lean
/-- Point removal (p. 264, NOTEBOOK N-23): removing a single point from a sampling sequence for
`𝓕^p_φ` (`1 ≤ p < ∞`) yields another sampling sequence. -/
theorem isSampling_diff_singleton {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hS : IsSampling φ p Γ) (γ₀ : ℂ) :
    IsSampling φ p (Γ \ {γ₀}) := sorry
```

### Detailed mathematical proof

If $\gamma_0 \notin \Gamma$, then $\Gamma \setminus \{\gamma_0\} = \Gamma$ and there is nothing to
prove. Assume $\gamma_0 \in \Gamma$, and let $C > 0$ be the sampling constant of $\Gamma$ in
$\mathcal{F}^p_\varphi$.

**Step 1 (Banach-space formulation).**
Consider the Banach spaces:
- $X := \mathcal{F}^p_\varphi$ equipped with $\|\cdot\|_{\varphi,p}$ (complete by `fock_tsum_memFock`, M02);
- $Z := \ell^p_\varphi(\Gamma)$, isometrically isomorphic to $\ell^p(\Gamma)$ via
  $a \mapsto (\gamma \mapsto a(\gamma) e^{-\varphi(\gamma)})$;
- $Z_0 := \ell^p_\varphi(\Gamma \setminus \{\gamma_0\})$.

Let $R : X \to Z$ be the restriction map $R(f) := f|\Gamma$, and let $\pi : Z \to Z_0$ be the
coordinate projection dropping the $\gamma_0$-entry (bounded linear of norm $\le 1$). Since
$C^{-1} \|R(f)\|_Z \le \|f\|_X \le C \|R(f)\|_Z$ for all $f \in X$, $R$ is an isomorphism onto its
range $Y := R(X)$, which is therefore a **closed linear subspace** of $Z$.

For any $\gamma \in \Gamma$, denote by $e_\gamma \in Z$ the normalized basis vector
$$e_\gamma(\gamma) := e^{\varphi(\gamma)}, \qquad e_\gamma(\gamma') := 0 \quad (\gamma' \in \Gamma \setminus \{\gamma\}),$$
so $\|e_\gamma\|_Z = 1$ and $\ker \pi = \mathbb{C}\, e_{\gamma_0}$. Note that the upper bound
$\|\pi(R(f))\|_{Z_0} \le \|R(f)\|_Z \le C \|f\|_X$ is automatic for $\Gamma \setminus \{\gamma_0\}$.
We consider two cases according to whether $e_{\gamma_0} \in Y$.

**Step 2 (Subcase A: $e_{\gamma_0} \notin Y$ — elementary 5-line `infDist` proof, NOTEBOOK N-23 part 1).**
Suppose $e_{\gamma_0} \notin Y$. Since $Y$ is a closed $\mathbb{C}$-subspace of $Z$ and $e_{\gamma_0} \notin Y$,
$$d := \operatorname{infDist}(e_{\gamma_0}, Y) > 0$$
by `Metric.infDist_pos_of_notMem_closure` (no Hahn–Banach or quotient spaces needed).
Now take any $f \in X$ and set $y := R(f) \in Y$. Decompose
$$y = c\, e_{\gamma_0} + y', \qquad c := f(\gamma_0) e^{-\varphi(\gamma_0)}, \qquad y'(\gamma_0) = 0,\quad y'(\gamma) = f(\gamma) \;\; (\gamma \neq \gamma_0).$$
Then $\|y'\|_Z = \|f | (\Gamma \setminus \{\gamma_0\})\|_{\varphi,p}$. We claim $|c| \le d^{-1} \|y'\|_Z$:
- If $c = 0$, this is trivial.
- If $c \ne 0$, then $c^{-1} y \in Y$, so
  $$d \le \|e_{\gamma_0} - c^{-1} y\|_Z = \|-c^{-1} y'\|_Z = |c|^{-1} \|y'\|_Z,$$
  giving $|c| \le d^{-1} \|y'\|_Z$.

By the triangle inequality in $Z$:
$$\|f|\Gamma\|_{\varphi,p} = \|y\|_Z \le |c|\,\|e_{\gamma_0}\|_Z + \|y'\|_Z \le (1 + d^{-1})\, \|f | (\Gamma \setminus \{\gamma_0\})\|_{\varphi,p}.$$
Combining with $\|f\|_{\varphi,p} \le C \|f|\Gamma\|_{\varphi,p}$ yields
$$\|f\|_{\varphi,p} \le C(1 + d^{-1})\, \|f | (\Gamma \setminus \{\gamma_0\})\|_{\varphi,p}$$
for every $f \in \mathcal{F}^p_\varphi$, proving `IsSampling φ p (Γ \ {γ₀})`.

**Step 3 (Subcase B: $e_{\gamma_0} \in Y$ — multiplicity-$k$ division and contradiction, NOTEBOOK N-23 part 2).**
We show that $e_{\gamma_0} \in Y$ is impossible. Suppose there exists $f \in \mathcal{F}^p_\varphi$
such that $f(\gamma_0) = e^{\varphi(\gamma_0)} \neq 0$ and $f(\gamma) = 0$ for all
$\gamma \in \Gamma \setminus \{\gamma_0\}$.

*Claim:* For **every** $\gamma_1 \in \Gamma$, we have $e_{\gamma_1} \in Y$.
- If $\gamma_1 = \gamma_0$, this is the assumption.
- If $\gamma_1 \in \Gamma \setminus \{\gamma_0\}$, then $f(\gamma_1) = 0$, while $f(\gamma_0) \neq 0$
  so $f \not\equiv 0$ on the connected domain $\mathbb{C}$. By
  `analyticOrderAt_ne_top_of_isPreconnected`, $f$ has a finite positive zero multiplicity
  $k := (\mathrm{analyticOrderAt}\;f\;\gamma_1).\mathrm{toNat} \ge 1$ at $\gamma_1$.
  Applying $k$-fold holomorphic division (`dslope` iterated $k$ times at $\gamma_1$) yields an entire
  function $h : \mathbb{C} \to \mathbb{C}$ such that
  $$f(z) = (z - \gamma_1)^k\, h(z) \quad (\forall z \in \mathbb{C}), \qquad h(\gamma_1) \neq 0.$$
  Define the entire function
  $$g(z) := (z - \gamma_0)\, h(z) = \frac{z - \gamma_0}{(z - \gamma_1)^k}\, f(z).$$
  Check the values of $g$ on $\Gamma$:
  - $g(\gamma_1) = (\gamma_1 - \gamma_0) h(\gamma_1) \neq 0$ (since $\gamma_1 \neq \gamma_0$ and $h(\gamma_1) \neq 0$);
  - $g(\gamma_0) = 0$;
  - for $\gamma \in \Gamma \setminus \{\gamma_0, \gamma_1\}$, $(\gamma - \gamma_1)^k h(\gamma) = f(\gamma) = 0$
    and $\gamma \neq \gamma_1$, so $h(\gamma) = 0$ and hence $g(\gamma) = 0$.
  Check $g \in \mathcal{F}^p_\varphi$: set $R_0 := \max(1, |\gamma_1 - \gamma_0| + 1)$. For every
  $z \in \mathbb{C}$ with $|z - \gamma_1| \ge R_0$, we have $|z - \gamma_1| \ge 1$ and $k \ge 1$, so
  $$|z - \gamma_0| \le |z - \gamma_1| + |\gamma_1 - \gamma_0| \le 2|z - \gamma_1| \le 2|z - \gamma_1|^k,$$
  hence $|g(z)| e^{-\varphi(z)} \le 2 |f(z)| e^{-\varphi(z)}$. On the compact disc
  $\overline{B(\gamma_1, R_0)}$, the continuous function $|g(z)| e^{-\varphi(z)}$ is bounded and
  therefore $L^p$-integrable. Thus $\|g\|_{\varphi,p} < \infty$, i.e. $g \in \mathcal{F}^p_\varphi$.
  Rescaling by $e^{\varphi(\gamma_1)} / g(\gamma_1)$ shows $e_{\gamma_1} = R\bigl((e^{\varphi(\gamma_1)}/g(\gamma_1)) g\bigr) \in Y$.

This proves $\{e_\gamma : \gamma \in \Gamma\} \subseteq Y$. Because $1 \le p < \infty$, the finite
linear span of $\{e_\gamma : \gamma \in \Gamma\}$ is **dense** in $Z = \ell^p_\varphi(\Gamma)$ (for
any $a \in Z$, the tails $\sum_{\gamma \notin F} |a(\gamma)|^p e^{-p\varphi(\gamma)}$ tend to $0$
along finite subsets $F \subseteq \Gamma$). Since $Y$ is closed in $Z$, it follows that $Y = Z$,
i.e. $R : \mathcal{F}^p_\varphi \to \ell^p_\varphi(\Gamma)$ is surjective, so $\Gamma$ is
**interpolating** for $\mathcal{F}^p_\varphi$. This contradicts
`not_isSampling_and_isInterpolating hφ hp Γ`.

Therefore Subcase B cannot occur, and Subcase A establishes `IsSampling φ p (Γ \ {γ₀})`. $\square$

---

## 6. Theorem 1 Necessity for $1 \le p < \infty$ (`theorem1_necessity`)

### Verbatim Lean statement

```lean
/-- **Theorem 1, necessity for `1 ≤ p < ∞` (pp. 249, 264):** If `Γ` is sampling for `𝓕^p_φ`, then
`Γ` is a finite union of uniformly separated sequences and contains a uniformly separated
subsequence `Γ' ⊆ Γ` with `D^-_φ(Γ') > 2/π`. -/
theorem theorem1_necessity {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Γ : Set ℂ} (hS : IsSampling φ p Γ) :
    IsFiniteUnionSeparated Γ ∧ ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ criticalDensity < lowerDensity μ Γ' :=
  sorry
```

### Detailed mathematical proof

**Step 1 (Finite union of separated sets and passage to a separated sampling subsequence).**
From `hS : IsSampling φ p Γ` with $p \neq \infty$, there exists $C > 0$ such that
$C^{-1} \|f|\Gamma\|_{\varphi,p} \le \|f\|_{\varphi,p}$, i.e., $\|f|\Gamma\|_{\varphi,p} \le C \|f\|_{\varphi,p}$,
for all $f \in \mathcal{F}^p_\varphi$. By `prop1 hφ hp hp' Γ` (M04), `IsFiniteUnionSeparated Γ`.

By `prop2 hφ hp hS` (M04), there exists a uniformly separated subsequence $\Gamma' \subseteq \Gamma$
(say $\eta$-separated) such that `IsSampling φ p Γ'`. Since $\Gamma'$ is uniformly separated,
$\Gamma'$ is closed (`IsClosed Γ'`).

**Step 2 (Reduction to $p = \infty$ sampling via Theorem 3).**
We claim that `IsSampling φ ∞ Γ'`. By `theorem3 hφ hΓ'_closed` (M06), it suffices to show that for
every $(\Lambda, \psi) \in W(\Gamma', \varphi) = \mathrm{WeakLimitSet}\;\mu\;\Gamma'$, $\Lambda$ is
a set of uniqueness for $\mathcal{F}^\infty_\psi$.

Fix $(\Lambda, \psi) \in W(\Gamma', \varphi)$:
1. By `exists_isBoundedLapWeight_of_tendstoLocallyUniformly` (M05), there exists a measure $\nu$
   such that `IsBoundedLapWeight ψ ν m M`.
2. Since $\Gamma'$ is $\eta$-separated, every translate $\Gamma' - a_j$ is $\eta$-separated, and
   $\Lambda$ is closed, `isSeparated_of_tendstoCompactwise` (M06) yields `IsSeparated Λ`.
3. By `lemma3 hφ hp hsep' hS' hW` (M06), $\Lambda$ is sampling for $\mathcal{F}^p_\psi$.
4. **Existence of three distinct points $\lambda_1, \lambda_2, \lambda_3 \in \Lambda$ (NOTEBOOK N-23 part 3):**
   By `corollary2 hψ hp hsep_Λ hS_Λ` (M08), $D^-_\psi(\Lambda) \ge 2/\pi > 0$. Any finite set
   $F \subseteq \mathbb{C}$ satisfies
   $\mathrm{densityQuot}\;\nu\;F\;r\;0 \le (\#F) / (m \pi r^2) \to 0$ as $r \to \infty$, hence
   $D^-_\psi(F) = 0 < 2/\pi$. Therefore $\Lambda$ is infinite, so we may pick three pairwise
   distinct points $\lambda_1, \lambda_2, \lambda_3 \in \Lambda$.
5. **Triple point removal:** Applying `isSampling_diff_singleton` three times to $(\psi, \nu, p)$
   (observing that subsets of a uniformly separated set remain uniformly separated):
   - $\Lambda_1 := \Lambda \setminus \{\lambda_1\}$ is sampling for $\mathcal{F}^p_\psi$;
   - $\Lambda_2 := \Lambda_1 \setminus \{\lambda_2\}$ is sampling for $\mathcal{F}^p_\psi$;
   - $\Lambda_3 := \Lambda_2 \setminus \{\lambda_3\} = \Lambda \setminus \{\lambda_1, \lambda_2, \lambda_3\}$
     is sampling for $\mathcal{F}^p_\psi$.
   In particular, $\Lambda_3$ is a uniqueness set for $\mathcal{F}^p_\psi$: if $g \in \mathcal{F}^p_\psi$
   vanishes on $\Lambda_3$, then $\|g\|_{\psi,p} \le C_3 \|g|\Lambda_3\|_{\psi,p} = 0$, hence $g = 0$.
6. **Division by $(z - \lambda_1)(z - \lambda_2)(z - \lambda_3)$:**
   Let $f \in \mathcal{F}^\infty_\psi$ vanish on $\Lambda$. In particular
   $f(\lambda_1) = f(\lambda_2) = f(\lambda_3) = 0$. Applying `dslope` successively at $\lambda_1$,
   $\lambda_2$, and $\lambda_3$ (using $\lambda_1, \lambda_2, \lambda_3$ pairwise distinct) yields an
   entire function $g : \mathbb{C} \to \mathbb{C}$ such that
   $$f(z) = (z - \lambda_1)(z - \lambda_2)(z - \lambda_3)\, g(z) \qquad (\forall z \in \mathbb{C}).$$
   We verify $g \in \mathcal{F}^p_\psi$: set $R_0 := 1 + \max(|\lambda_1|, |\lambda_2|, |\lambda_3|)$.
   For $|z| \ge 2 R_0$, each factor satisfies $|z - \lambda_i| \ge |z| - R_0 \ge \frac{1}{2}|z|$, so
   $|(z - \lambda_1)(z - \lambda_2)(z - \lambda_3)| \ge \frac{1}{8}|z|^3$, and hence
   $$|g(z)|\, e^{-\psi(z)} \le \frac{8}{|z|^3}\, |f(z)|\, e^{-\psi(z)} \le \frac{8 \|f\|_{\psi,\infty}}{|z|^3}.$$
   Let $r := p.\mathrm{toReal} \in [1, \infty)$. Since $3r \ge 3 > 2$ (this is why **three** points
   are required: for $p = 1$, $|z|^{-2}$ is not integrable on $\{|z| \ge 2R_0\}$, whereas $|z|^{-3}$
   is), polar coordinates give:
   $$\int_{|z| \ge 2 R_0} \bigl(|g(z)| e^{-\psi(z)}\bigr)^r d\sigma(z) \le (8 \|f\|_{\psi,\infty})^r \cdot 2\pi \int_{2 R_0}^\infty \rho^{1 - 3r}\, d\rho = (8 \|f\|_{\psi,\infty})^r \cdot \frac{2\pi}{3r - 2} (2 R_0)^{2 - 3r} < \infty.$$
   On the compact disc $\overline{B(0, 2 R_0)}$, the continuous function $|g(z)| e^{-\psi(z)}$ is
   bounded, hence $L^p$-integrable. Thus $g \in \mathcal{F}^p_\psi$.

   Moreover, for every $\lambda \in \Lambda_3 = \Lambda \setminus \{\lambda_1, \lambda_2, \lambda_3\}$,
   we have $(\lambda - \lambda_1)(\lambda - \lambda_2)(\lambda - \lambda_3) \neq 0$ and
   $f(\lambda) = 0$, so $g(\lambda) = 0$. Since $\Lambda_3$ is a uniqueness set for $\mathcal{F}^p_\psi$,
   we obtain $g = 0$, and therefore $f = 0$.

Thus every $(\Lambda, \psi) \in W(\Gamma', \varphi)$ has $\Lambda$ a uniqueness set for
$\mathcal{F}^\infty_\psi$. By `theorem3`, `IsSampling φ ∞ Γ'` holds.

**Step 3 (Conclusion).**
Applying `theorem1_top_necessity hφ` to `Γ'` yields a uniformly separated subsequence
$\Gamma'' \subseteq \Gamma' \subseteq \Gamma$ with `criticalDensity < lowerDensity μ Γ''`. $\square$
