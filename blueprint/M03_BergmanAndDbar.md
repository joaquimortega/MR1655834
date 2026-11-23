# M03 — Unified Delin–Berndtsson $\bar\partial$-Engine, Theorems A & B, Bergman Projection, and Duality (`BeurlingDensity.BergmanAndDbar`)

- **Lean file:** `BeurlingDensity/BergmanAndDbar.lean`
- **Namespace:** `BD`
- **Paper reference:** §3, Theorems A & B and Corollary (pp. 251–252), §4 ($p = \infty$ duality, p. 256), §5 (Hahn–Banach reproducing formula, p. 259).
- **Notebook cross-references:**
  - **N-05** (typo in Theorem B: $F^2_\varphi$ vs $\mathcal{F}^2_\varphi$);
  - **N-06** (uniformity of Theorem A constant in $m, M$);
  - **N-07** (uniform peak function in $\mathcal{F}^p_\varphi$ from Theorem B + diagonal lower bound $K(z, z) \gtrsim e^{2\varphi(z)}$);
  - **N-11** (repair and simplification of `IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ` via $f_R = P_\varphi(\mathbf{1}_{D(0,R)} f)$ and Hahn–Banach).

> [!NOTE]
> **Local-finiteness hypothesis in `exists_l1_reproducing_of_isSamplingZero`:** As formalized in `BeurlingDensity/BergmanAndDbar.lean` (lines 119–125), `exists_l1_reproducing_of_isSamplingZero` includes `(hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)`. Without local finiteness, the sharp constant `(∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≤ C` is false (see the explicit counterexample in Section 2.7). Meanwhile `isSampling_top_iff_zero` holds unconditionally for arbitrary $\Gamma \subseteq \mathbb{C}$ by first passing to a maximal $\delta$-separated subset $\Gamma' \subseteq \Gamma$.

---

## 1. Dependencies

| Source | Declarations used | Role |
|---|---|---|
| `BD` (M00: `Defs.lean`) | `dbar`, `paperLap`, `IsWeakDbarSol`, `IsBoundedLapWeight`, `fockNorm`, `MemFock`, `MemFockZero`, `seqNorm`, `IsSampling`, `IsSamplingZero`, `IsBergmanKernel` | Target definitions |
| `BD` (M01: `Regularization.lean`) | `paperLap_eq_boc_lap`, `dbar_eq_boc_dbar`, `isWeakDbarSol_iff_boc`, `exists_smooth_mollification`, `fockNorm_le_of_abs_sub_le` | Smooth reduction $\psi_\delta \to \varphi$ for Theorems A, B, and diagonal lower bound |
| `BD` (M02: `LocalEstimates.lean`) | `exists_local_holo_approx_deriv`, `exists_local_pointwise_bound`, `lemma1_pointwise`, `lemma1_lipschitz`, `fock_tsum_memFock`, `exists_subseq_tendstoLocallyUniformly_fock` | Local holomorphic $h$ with gradient bound (Theorem B datum $g$), $L^2$-to-pointwise decay, completeness of $\mathcal{F}^2_\varphi$, Montel passage $\psi_\delta \to \varphi$ |
| `BOC` (`BerndtssonOrtegaCerda.Dbar.Hormander`) | `BOC.hormander` | Hörmander $L^2$-estimate in weights $2\varphi$, $2\varphi + 2\varepsilon\rho_N$, and $2\psi + \mathrm{wFun}$ |
| `BOC` (`BerndtssonOrtegaCerda.Complex.Pompeiu`, `Weyl`, `LocalApprox`) | `BOC.cauchyTransform`, `BOC.norm_cauchyTransform_le`, `BOC.integral_mul_cauchyTransform_comm`, `BOC.pompeiu`, `BOC.isWeakDbarSol_cauchyTransform`, `BOC.differentiableOn_cauchyTransform`, `BOC.IsWeakDbarSol.exists_holomorphic`, `BOC.removable_of_lintegral_div_normSq`, `BOC.exists_local_holo_approx` | Local Cauchy transform in Theorem A; Weyl's lemma; removable singularity at $z$ for `bergmanKernel_diag_lower` |
| `BOC` (`BerndtssonOrtegaCerda.Potential.Radial`, `Calculus.Wirtinger`, `Calculus.Polar`) | `BOC.cutProfile`, `BOC.kernel`, `BOC.wFun`, `BOC.wFun_nonpos`, `BOC.wFun_eq_zero`, `BOC.lap_wFun`, `BOC.kernel_le`, `BOC.exists_wFun_ge`, `BOC.dbar_cplx_comp_normSq`, `BOC.lap_comp_normSq`, `BOC.dbar_mul`, `BOC.dbar_cexp`, `BOC.lintegral_comp_norm_sub`, `BOC.lintegral_inv_norm_sub_ball` | Smooth truncation $\chi_N$ in Delin–Berndtsson; singular weight $\mathrm{wFun}$ in diagonal lower bound; radial kernel $\eta$ in Theorem B; polar exponential integrals |
| Mathlib | `Submodule.orthogonalProjectionOnto`, `InnerProductSpace.toDual`, `exists_extension_norm_eq`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `tendsto_integral_of_dominated_convergence`, `lintegral_iSup'`, `lintegral_prod`, `zorn_subset_nonempty` | Orthogonal projection onto $\mathcal{F}^2_\varphi$, Riesz representation, Hahn–Banach on $c_0(\Gamma')$, differentiation under the integral, MCT/DCT, Zorn's lemma |

---

## 2. Detailed Proofs

### 2.1 Delin–Berndtsson exponential decay for canonical $\bar\partial$-solutions

```lean
theorem delin_berndtsson_decay (m M r₀ : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hr₀ : 0 < r₀) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (ζ₀ : ℂ) (g : ℂ → ℂ), AEStronglyMeasurable g volume →
        (∀ z ∉ ball ζ₀ r₀, g z = 0) →
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
          (∀ f : ℂ → ℂ, MemFock φ 2 f →
            ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0) ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z ζ₀)) ≤
            ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))
```

**Detailed proof (Delin 1998 / Berndtsson 2003).**
Let $\beta := \mathrm{BOC.cutProfile}\,0\,1 \in C^\infty(\mathbb{R})$, so $0 \le \beta \le 1$, $\beta(s) = 1$ for $s \le 0$, $\beta(s) = 0$ for $s \ge 1$, and $\beta' \le 0$. Set $B_0 := \sup_{s \in [0, 1]} |\beta'(s)| < \infty$ (an absolute constant). Define
$$\varepsilon := \min\!\left(\frac{2m}{B_0 + 1},\; \frac{\sqrt{m}}{2}\right) > 0, \qquad C := \frac{4}{m}\,e^{2\varepsilon(1 + r_0)} > 0.$$
Notice both $\varepsilon$ and $C$ depend **only on $m$ and $r_0$** (hence only on $m, M, r_0$).

Now fix $\varphi \in C^2(\mathbb{C})$ with $m \le \mathrm{paperLap}\,\varphi \le M$, $\zeta_0 \in \mathbb{C}$, and measurable $g$ supported in $D(\zeta_0, r_0)$ with $I_g := \int_{\mathbb{C}} |g|^2 e^{-2\varphi}\,d\sigma < \infty$.

**Step 1: Construct the canonical ($L^2(e^{-2\varphi})$-minimal) solution $u$ of $\bar\partial u = g$.**
Apply `BOC.hormander` on $\Omega = \mathbb{C}$ with weight $\psi = 2\varphi$ ($\Delta_{\mathrm{paper}}(2\varphi) \ge 2m$) and $\Lambda \equiv 2m$: this produces a weak solution $u_0$ of $\bar\partial u_0 = g$ on $\mathbb{C}$ with
$$\int_{\mathbb{C}} |u_0|^2 e^{-2\varphi}\,d\sigma \le \frac{1}{2m}\,I_g < \infty.$$
Consider the weighted Hilbert space $H := L^2(\mathbb{C}, e^{-2\varphi}\,d\sigma)$ (isometric to `Lp ℂ 2 volume` via $v \mapsto v e^{-\varphi}$). The subspace $\mathcal{F}^2_\varphi \subseteq H$ is **closed** in $H$ (every Cauchy sequence in $\mathcal{F}^2_\varphi$ has a subsequence with summable norm differences, hence converges in $\mathcal{F}^2_\varphi$ by `fock_tsum_memFock`!). Let $P : H \to \mathcal{F}^2_\varphi$ be the orthogonal projection (`Submodule.orthogonalProjectionOnto`), and set
$$u := u_0 - P(u_0).$$
Then:
- $P(u_0)$ is entire, so $\bar\partial(P u_0) = 0$ weakly, whence `IsWeakDbarSol univ u g`;
- $u \perp \mathcal{F}^2_\varphi$ in $H$, i.e., $\int_{\mathbb{C}} u\,\bar f\,e^{-2\varphi}\,d\sigma = 0$ for every $f \in \mathcal{F}^2_\varphi$;
- $\|u\|_H^2 \le \|u_0\|_H^2 \le \frac{1}{2m} I_g < \infty$.

**Step 2: Smooth bounded concave truncations $\rho_N$ of $\tilde\rho(z) = \sqrt{1 + |z - \zeta_0|^2}$.**
We cannot immediately plug $u e^{2\varepsilon \tilde\rho}$ into the orthogonality identity because $u e^{2\varepsilon \tilde\rho}$ is not yet known to lie in $L^2(e^{-2\varphi})$. Instead, define for each $N \in \mathbb{N}$ ($N \ge 1$):
$$\chi_N(s) := \int_0^s \beta(\tau - N)\,d\tau, \qquad \tilde\rho(z) := \sqrt{1 + |z - \zeta_0|^2}, \qquad \rho_N(z) := \chi_N(\tilde\rho(z)).$$
Verify the properties of $\tilde\rho$ and $\rho_N$:
1. Writing $\tilde\rho(z) = F(|z - \zeta_0|^2)$ with $F(t) = (1 + t)^{1/2}$, `BOC.dbar_cplx_comp_normSq` and `BOC.lap_comp_normSq` give
   $$\bar\partial \tilde\rho(z) = \frac{z - \zeta_0}{2\sqrt{1 + |z - \zeta_0|^2}} \implies |\bar\partial \tilde\rho(z)| < \frac{1}{2},$$
   $$\Delta_{\mathrm{paper}} \tilde\rho(z) = F'(t) + t F''(t) = \frac{1}{2}(1 + t)^{-1/2} - \frac{t}{4}(1 + t)^{-3/2} = \frac{2 + t}{4(1 + t)^{3/2}} \in \left(0, \frac{1}{2}\right].$$
2. For $\chi_N \in C^\infty(\mathbb{R})$:
   - $\chi_N(s) = s$ on $[0, N]$, and $\chi_N(s) = \chi_N(N + 1) \in [N, N + 1]$ for all $s \ge N + 1$, so $0 \le \rho_N(z) \le N + 1$ (**bounded!**);
   - $\chi_N(s) \uparrow s$ monotonically as $N \to \infty$ for every $s \ge 0$;
   - $\chi_N'(s) = \beta(s - N) \in [0, 1]$ and $\chi_N''(s) = \beta'(s - N) \in [-B_0, 0]$.
3. By the Wirtinger chain rule on $\rho_N = \chi_N \circ \tilde\rho \in C^\infty(\mathbb{C})$:
   $$|\bar\partial \rho_N(z)| = \chi_N'(\tilde\rho(z))\,|\bar\partial \tilde\rho(z)| \le \frac{1}{2},$$
   $$\Delta_{\mathrm{paper}} \rho_N(z) = \chi_N''(\tilde\rho(z))\,|\bar\partial \tilde\rho(z)|^2 + \chi_N'(\tilde\rho(z))\,\Delta_{\mathrm{paper}} \tilde\rho(z) \ge -B_0 \cdot \frac{1}{4} + 0 = -\frac{B_0}{4}.$$

**Step 3: Solve $\bar\partial w = \bar\partial(u e^{2\varepsilon \rho_N})$ in the tilted weight $\psi_N := 2\varphi + 2\varepsilon \rho_N$.**
Fix $N \ge 1$, and set $v := u e^{2\varepsilon \rho_N}$.
1. **Weak $\bar\partial v$:** For every test function $\alpha \in C^\infty_c(\mathbb{C})$, applying `IsWeakDbarSol univ u g` to $\tilde\alpha := e^{2\varepsilon \rho_N} \alpha \in C^\infty_c(\mathbb{C})$ (with $\bar\partial \tilde\alpha = e^{2\varepsilon \rho_N}\bar\partial\alpha + 2\varepsilon (\bar\partial \rho_N) e^{2\varepsilon \rho_N}\alpha$) gives `IsWeakDbarSol univ v F_N`, where
   $$F_N := g e^{2\varepsilon \rho_N} + 2\varepsilon (\bar\partial \rho_N)\,u e^{2\varepsilon \rho_N}.$$
2. **Finiteness in $L^2(e^{-\psi_N})$:** Because $0 \le \rho_N \le N + 1$ is bounded, both $u$ and $g$ have finite integral against $e^{-2\varphi + 2\varepsilon \rho_N}$:
   $$J_N := \int_{\mathbb{C}} |u|^2 e^{-2\varphi + 2\varepsilon \rho_N}\,d\sigma \le e^{2\varepsilon(N + 1)} \|u\|_H^2 < \infty.$$
   Moreover, using $|a + b|^2 \le 2|a|^2 + 2|b|^2$ and $|\bar\partial \rho_N| \le 1/2$,
   $$|F_N|^2 e^{-\psi_N} = |F_N|^2 e^{-2\varphi - 2\varepsilon \rho_N} \le 2 |g|^2 e^{-2\varphi + 2\varepsilon \rho_N} + 8\varepsilon^2 |\bar\partial \rho_N|^2 |u|^2 e^{-2\varphi + 2\varepsilon \rho_N} \le 2 |g|^2 e^{-2\varphi + 2\varepsilon \rho_N} + 2\varepsilon^2 |u|^2 e^{-2\varphi + 2\varepsilon \rho_N},$$
   which is integrable on $\mathbb{C}$!
3. **Laplacian lower bound for $\psi_N$:** By choice of $\varepsilon \le \frac{2m}{B_0 + 1}$,
   $$\Delta_{\mathrm{paper}} \psi_N = 2\Delta_{\mathrm{paper}} \varphi + 2\varepsilon \Delta_{\mathrm{paper}} \rho_N \ge 2m - 2\varepsilon \frac{B_0}{4} = 2m - \frac{\varepsilon B_0}{2} \ge m.$$
4. **Apply `BOC.hormander` in weight $\psi_N$ with $\Lambda \equiv m$:** There exists $w$ solving $\bar\partial w = F_N$ weakly on $\mathbb{C}$ with
   $$\int_{\mathbb{C}} |w|^2 e^{-2\varphi - 2\varepsilon \rho_N}\,d\sigma \le \frac{1}{m} \int_{\mathbb{C}} |F_N|^2 e^{-2\varphi - 2\varepsilon \rho_N}\,d\sigma \le \frac{2}{m} \int_{\mathbb{C}} |g|^2 e^{-2\varphi + 2\varepsilon \rho_N}\,d\sigma + \frac{2\varepsilon^2}{m}\,J_N.$$

**Step 4: Use $u \perp \mathcal{F}^2_\varphi$ and absorb $\frac{2\varepsilon^2}{m} J_N$.**
1. Since $\bar\partial(v - w) = F_N - F_N = 0$ weakly on $\mathbb{C}$, Weyl's lemma (`BOC.IsWeakDbarSol.exists_holomorphic`) produces an entire function $H$ agreeing a.e. with $v - w$.
2. Because $\rho_N$ is bounded ($0 \le \rho_N \le N + 1$), BOTH $v = u e^{2\varepsilon\rho_N}$ and $w$ lie in $L^2(e^{-2\varphi})$:
   $$\int |v|^2 e^{-2\varphi} \le e^{4\varepsilon(N+1)} \|u\|_H^2 < \infty, \qquad \int |w|^2 e^{-2\varphi} \le e^{2\varepsilon(N+1)} \int |w|^2 e^{-2\varphi - 2\varepsilon\rho_N} < \infty.$$
   Hence $H \in \mathcal{F}^2_\varphi$!
3. By orthogonality $u \perp H$ in $L^2(e^{-2\varphi})$:
   $$0 = \int_{\mathbb{C}} u\,\overline{(v - w)}\,e^{-2\varphi}\,d\sigma = \int_{\mathbb{C}} |u|^2 e^{-2\varphi + 2\varepsilon \rho_N}\,d\sigma - \int_{\mathbb{C}} u\,\bar w\,e^{-2\varphi}\,d\sigma,$$
   so
   $$J_N = \int_{\mathbb{C}} \big(u e^{-\varphi + \varepsilon\rho_N}\big)\,\overline{\big(w e^{-\varphi - \varepsilon\rho_N}\big)}\,d\sigma \le J_N^{1/2} \left(\int_{\mathbb{C}} |w|^2 e^{-2\varphi - 2\varepsilon\rho_N}\,d\sigma\right)^{1/2}$$
   by Cauchy–Schwarz. Since $J_N < \infty$, cancelling $J_N^{1/2}$ (trivial if $J_N = 0$) gives
   $$J_N \le \int_{\mathbb{C}} |w|^2 e^{-2\varphi - 2\varepsilon\rho_N}\,d\sigma \le \frac{2}{m} \int_{\mathbb{C}} |g|^2 e^{-2\varphi + 2\varepsilon\rho_N}\,d\sigma + \frac{2\varepsilon^2}{m}\,J_N.$$
4. By choice of $\varepsilon \le \frac{\sqrt{m}}{2}$, we have $\frac{2\varepsilon^2}{m} \le \frac{1}{2}$. Because $J_N < \infty$, subtracting $\frac{1}{2} J_N$ yields
   $$\frac{1}{2}\,J_N \le \frac{2}{m} \int_{D(\zeta_0, r_0)} |g|^2 e^{-2\varphi + 2\varepsilon\rho_N}\,d\sigma.$$
   On $D(\zeta_0, r_0)$, $\rho_N(z) \le \tilde\rho(z) = \sqrt{1 + |z - \zeta_0|^2} \le 1 + r_0$, so
   $$J_N = \int_{\mathbb{C}} |u|^2 e^{-2\varphi + 2\varepsilon\rho_N}\,d\sigma \le \frac{4}{m}\,e^{2\varepsilon(1 + r_0)}\,I_g = C\,I_g.$$

**Step 5: Let $N \to \infty$ by Monotone Convergence.**
Since $u$ does not depend on $N$ and $\rho_N(z) \uparrow \tilde\rho(z) \ge |z - \zeta_0|$ pointwise monotonically as $N \to \infty$, `lintegral_iSup'` yields
$$\int^-_{\mathbb{C}} \mathrm{ofReal}\big(|u(z)|^2 e^{-2\varphi(z) + 2\varepsilon|z - \zeta_0|}\big)\,d\sigma(z) \le \sup_{N \ge 1} J_N \le \mathrm{ofReal}(C)\,\int^-_{\mathbb{C}} \mathrm{ofReal}\big(|g(z)|^2 e^{-2\varphi(z)}\big)\,d\sigma(z). \quad\square$$

---

### 2.2 Theorem B: Existence and exponential decay of the Bergman kernel (Christ [4], p. 251)

```lean
theorem theoremB (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K ∧
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ)
```

**Detailed proof.**

**Part 1: Existence and uniqueness of $K_\varphi$ for any `IsBoundedLapWeight φ μ m M`.**
The subspace $\mathcal{F}^2_\varphi \subseteq L^2(\mathbb{C}, e^{-2\varphi}\,d\sigma)$ is a complex Hilbert space (`fock_tsum_memFock` gives completeness). For every fixed $\zeta \in \mathbb{C}$, the point-evaluation map $\mathrm{ev}_\zeta : f \mapsto f(\zeta)$ is a bounded linear functional on $\mathcal{F}^2_\varphi$ by `lemma1_pointwise` ($|f(\zeta)| \le C_0(M) e^{\varphi(\zeta)} \|f\|_{\varphi, 2}$). By the Riesz representation theorem (`InnerProductSpace.toDual`), there exists a unique $k_\zeta \in \mathcal{F}^2_\varphi$ such that
$$f(\zeta) = \langle f, k_\zeta \rangle_\varphi = \int_{\mathbb{C}} f(w)\,\overline{k_\zeta(w)}\,e^{-2\varphi(w)}\,d\sigma(w) \qquad \forall f \in \mathcal{F}^2_\varphi.$$
Define $K_\varphi(z, \zeta) := k_\zeta(z)$. Then:
- $z \mapsto K_\varphi(z, \zeta) = k_\zeta(z) \in \mathcal{F}^2_\varphi$;
- $K_\varphi(z, \zeta) = \langle k_\zeta, k_z \rangle_\varphi = \overline{\langle k_z, k_\zeta \rangle_\varphi} = \overline{K_\varphi(\zeta, z)}$;
- $f(z) = \langle f, k_z \rangle_\varphi = \int_{\mathbb{C}} f(\zeta)\,\overline{K_\varphi(\zeta, z)}\,e^{-2\varphi(\zeta)}\,d\sigma(\zeta) = \int_{\mathbb{C}} K_\varphi(z, \zeta)\,f(\zeta)\,e^{-2\varphi(\zeta)}\,d\sigma(\zeta)$.
Thus `IsBergmanKernel φ K_φ` holds (and $K_\varphi$ is uniquely determined).

**Part 2: Uniform off-diagonal decay for $C^2$ weights $\varphi$ with $m \le \Delta\varphi \le M$.**
Let $(C_{\mathrm{DB}}, \varepsilon)$ be the constants from `delin_berndtsson_decay m M 1` ($r_0 = 1$). Fix $\varphi \in C^2(\mathbb{C})$ with $m \le \mathrm{paperLap}\,\varphi \le M$, and fix $\zeta_0 \in \mathbb{C}$.

1. **Local reproducing datum $G(w) = \eta(w - \zeta_0) e^{2\varphi(w) - \overline{h(w)}}$:**
   Let $\eta := \mathrm{BOC.kernel}\,(1/4)\,1 \in C^\infty_c(D(0, 1))$ be a fixed smooth radial kernel with $\int \eta\,d\sigma = 1$. Apply `exists_local_holo_approx_deriv` (M02) to $\varphi$ on $D(\zeta_0, 2) \subset D(\zeta_0, 3)$ to obtain $h$ holomorphic on $D(\zeta_0, 2)$ with $h(\zeta_0) = 0$ and
   $$|\varphi(w) - \varphi(\zeta_0) - \mathrm{Re}\,h(w)| \le 192 M, \qquad \|\mathrm{fderiv}\,\mathbb{R}(\varphi - \mathrm{Re}\,h)(w)\|_{\mathrm{op}} \le 48 M \qquad \forall w \in D(\zeta_0, 2).$$
   Define $G : \mathbb{C} \to \mathbb{C}$ by
   $$G(w) := \begin{cases} \eta(w - \zeta_0)\,e^{2\varphi(w) - \overline{h(w)}} & w \in D(\zeta_0, 1), \\ 0 & w \notin D(\zeta_0, 1). \end{cases}$$
   Since $\mathrm{tsupport}(\eta(\cdot - \zeta_0)) \subseteq \overline{D(\zeta_0, 1)} \subset D(\zeta_0, 2)$ (in fact $\eta(u) = 0$ for $|u| \ge 1$), $G \in C^2_c(\mathbb{C})$ with support in $D(\zeta_0, 1)$.

2. **Reproducing property of $G$:** For every entire $f \in \mathcal{F}^2_\varphi$,
   $$\langle f, G \rangle_\varphi = \int_{D(\zeta_0, 1)} f(w)\,\overline{\eta(w - \zeta_0) e^{2\varphi(w) - \overline{h(w)}}}\,e^{-2\varphi(w)}\,d\sigma(w) = \int_{D(\zeta_0, 1)} \big(f(w) e^{-h(w)}\big)\,\eta(w - \zeta_0)\,d\sigma(w).$$
   Because $w \mapsto f(w) e^{-h(w)}$ is holomorphic on $D(\zeta_0, 2) \supset \overline{D(\zeta_0, 1)}$ and $\eta$ is radial with integral $1$, polar coordinates (`BOC.integral_eq_integral_circleAverage`) plus the Cauchy mean-value property (`DiffContOnCl.circleAverage`) give
   $$\langle f, G \rangle_\varphi = f(\zeta_0) e^{-h(\zeta_0)} = f(\zeta_0)!$$

3. **Uniform $L^2(e^{-2\varphi})$ bounds on $G$ and $\bar\partial G$:**
   On $D(\zeta_0, 1)$, we have $\mathrm{Re}(2\varphi - \overline{h}) = 2\varphi - \mathrm{Re}\,h$, so
   $$|e^{2\varphi(w) - \overline{h(w)}}|^2 e^{-2\varphi(w)} = e^{2(\varphi(w) - \mathrm{Re}\,h(w))} = e^{2(\varphi(w) - \varphi(\zeta_0) - \mathrm{Re}\,h(w))} e^{2\varphi(\zeta_0)} \le e^{384 M} e^{2\varphi(\zeta_0)}.$$
   Hence $\|G\|_{\varphi, 2}^2 \le \pi \|\eta\|_\infty^2 e^{384 M} e^{2\varphi(\zeta_0)} =: A_1(M) e^{2\varphi(\zeta_0)}$.

   Next compute $\bar\partial G$ on $D(\zeta_0, 1)$! Because $h$ is holomorphic ($\bar\partial h = 0$, $\partial h = h'$), we have $\bar\partial(\overline{h}) = \overline{h'} = 2\bar\partial(\mathrm{Re}\,h)$, and therefore
   $$\bar\partial\big(2\varphi - \overline{h}\big) = 2\bar\partial\varphi - 2\bar\partial(\mathrm{Re}\,h) = 2\,\bar\partial(\varphi - \mathrm{Re}\,h)!$$
   This exact cancellation is the entire reason for placing $-\overline{h(w)}$ (and not $-2\overline{h(w)}$) in the exponent of $G$. Since $|\bar\partial F| \le \|DF\|_{\mathrm{op}}$, we have $|\bar\partial(2\varphi - \overline{h})(w)| \le 2 \cdot 48 M = 96 M$ on $D(\zeta_0, 1)$, so
   $$|\bar\partial G(w)| = \big|(\bar\partial \eta)(w - \zeta_0) + 2\eta(w - \zeta_0)\,\bar\partial(\varphi - \mathrm{Re}\,h)(w)\big|\cdot |e^{2\varphi(w) - \overline{h(w)}}|$$
   satisfies
   $$|\bar\partial G(w)|^2 e^{-2\varphi(w)} \le \big(\|\bar\partial\eta\|_\infty + 96 M \|\eta\|_\infty\big)^2 e^{384 M} e^{2\varphi(\zeta_0)} \qquad \forall w \in D(\zeta_0, 1),$$
   and $\bar\partial G(w) = 0$ outside $D(\zeta_0, 1)$. Integrating over $D(\zeta_0, 1)$ gives
   $$\int_{\mathbb{C}} |\bar\partial G|^2 e^{-2\varphi}\,d\sigma \le A_2(M)\,e^{2\varphi(\zeta_0)}.$$

4. **Identify $K_\varphi(\cdot, \zeta_0) = G - u$:**
   Apply `delin_berndtsson_decay` (with $r_0 = 1$) to $g := \bar\partial G$: we get $u \perp \mathcal{F}^2_\varphi$ solving $\bar\partial u = \bar\partial G$ weakly on $\mathbb{C}$ with
   $$\int_{\mathbb{C}} |u(w)|^2 e^{-2\varphi(w) + 2\varepsilon|w - \zeta_0|}\,d\sigma(w) \le C_{\mathrm{DB}} A_2(M)\,e^{2\varphi(\zeta_0)}.$$
   Since $\bar\partial(G - u) = 0$ weakly on $\mathbb{C}$, Weyl's lemma (`BOC.IsWeakDbarSol.exists_holomorphic`) produces an entire function $H \in \mathcal{F}^2_\varphi$ with $H = G - u$ a.e. For every $f \in \mathcal{F}^2_\varphi$,
   $$\langle f, H \rangle_\varphi = \langle f, G \rangle_\varphi - \langle f, u \rangle_\varphi = f(\zeta_0) - 0 = f(\zeta_0),$$
   so by uniqueness of the Riesz representer, $H(z) = K_\varphi(z, \zeta_0)$ for all $z \in \mathbb{C}$. Moreover, since $H \perp u$ and $G = H + u$, $\|H\|_{\varphi, 2} \le \|G\|_{\varphi, 2} \le \sqrt{A_1(M)}\,e^{\varphi(\zeta_0)}$.

5. **Convert $L^2$-decay to pointwise off-diagonal decay:**
   Let $C_{\mathrm{pt}} = C_{\mathrm{pt}}(M)$ be the constant from `exists_local_pointwise_bound M 1` ($p = 2, r = 1$).
   - **Far regime ($|z - \zeta_0| \ge 2$):** Then $D(z, 1) \cap D(\zeta_0, 1) = \emptyset$, so $G \equiv 0$ on $D(z, 1)$ and $K_\varphi(\cdot, \zeta_0) = -u$ a.e. on $D(z, 1)$. For $w \in D(z, 1)$, $|w - \zeta_0| \ge |z - \zeta_0| - 1$, so $e^{-2\varphi(w)} \le e^{2\varepsilon - 2\varepsilon|z - \zeta_0|} e^{-2\varphi(w) + 2\varepsilon|w - \zeta_0|}$. Applying `exists_local_pointwise_bound` ($p = 2, r = 1$) to $K_\varphi(\cdot, \zeta_0)$ on $D(z, 1)$ gives
     $$|K_\varphi(z, \zeta_0)|^2 e^{-2\varphi(z)} \le C_{\mathrm{pt}}^2 \int_{D(z, 1)} |u(w)|^2 e^{-2\varphi(w)}\,d\sigma(w) \le C_{\mathrm{pt}}^2 e^{2\varepsilon} C_{\mathrm{DB}} A_2(M)\,e^{2\varphi(\zeta_0) - 2\varepsilon|z - \zeta_0|}.$$
   - **Near regime ($|z - \zeta_0| < 2$):** By `lemma1_pointwise` ($p = 2$) and $\|K_\varphi(\cdot, \zeta_0)\|_{\varphi, 2} \le \sqrt{A_1(M)}\,e^{\varphi(\zeta_0)}$,
     $$|K_\varphi(z, \zeta_0)| e^{-\varphi(z)} \le C_{\mathrm{pt}} \sqrt{A_1(M)}\,e^{\varphi(\zeta_0)} \le C_{\mathrm{pt}} \sqrt{A_1(M)} e^{2\varepsilon}\,e^{\varphi(\zeta_0) - \varepsilon|z - \zeta_0|}.$$
   Setting $C_B(m, M) := C_{\mathrm{pt}}(M) e^{2\varepsilon} \max\big(\sqrt{C_{\mathrm{DB}} A_2(M)},\, \sqrt{A_1(M)}\big)$ gives $|K_\varphi(z, \zeta_0)| \le C_B e^{\varphi(z) + \varphi(\zeta_0) - \varepsilon|z - \zeta_0|}$ for all $z, \zeta_0 \in \mathbb{C}$ and all $C^2$ weights $\varphi$ with $m \le \Delta\varphi \le M$.

**Part 3: Passage from $C^2$ weights to arbitrary `IsBoundedLapWeight φ μ m M`.**
Let $\psi_n$ ($n \ge 1$) be the smooth mollification of $\varphi$ with $\delta = 1/n$ (`exists_smooth_mollification`), so $0 \le \psi_n - \varphi \le M / n^2$ (hence $\psi_n \to \varphi$ uniformly on $\mathbb{C}$) and $m \le \mathrm{paperLap}\,\psi_n \le M$. Let $K_n$ be the Bergman kernel of $\psi_n$. By Part 2,
$$|K_n(z, \zeta)| \le C_B e^{\psi_n(z) + \psi_n(\zeta) - \varepsilon|z - \zeta|} \qquad \forall n \ge 1,\; \forall z, \zeta \in \mathbb{C}.$$
Fix $\zeta \in \mathbb{C}$. Since $|K_n(z, \zeta)| \le \big(C_B e^{\varphi(\zeta) + M}\big) e^{\psi_n(z)}$, Montel's theorem (`exists_subseq_tendstoLocallyUniformly_fock`) extracts a subsequence $K_{n_j}(\cdot, \zeta)$ converging locally uniformly to an entire function $H$ satisfying
$$|H(z)| \le C_B e^{\varphi(z) + \varphi(\zeta) - \varepsilon|z - \zeta|} \qquad \forall z \in \mathbb{C}.$$
In particular $H \in \mathcal{F}^2_\varphi$. For every $f \in \mathcal{F}^2_\varphi$, we also have $f \in \mathcal{F}^2_{\psi_n}$ (`memFock_iff_of_abs_sub_le`), so
$$f(\zeta) = \int_{\mathbb{C}} f(w)\,\overline{K_{n_j}(w, \zeta)}\,e^{-2\psi_{n_j}(w)}\,d\sigma(w).$$
Because $\psi_{n_j} \ge \varphi$, the integrand is dominated uniformly in $j$ by
$$|f(w)\,\overline{K_{n_j}(w, \zeta)}\,e^{-2\psi_{n_j}(w)}| \le C_B e^{\varphi(\zeta) + M}\,\big(|f(w)| e^{-\varphi(w)}\big)\,e^{-\varepsilon|w - \zeta|} \in L^1(\mathbb{C})$$
(product of two $L^2(\mathbb{C})$ functions!). By the Dominated Convergence Theorem as $j \to \infty$,
$$f(\zeta) = \int_{\mathbb{C}} f(w)\,\overline{H(w)}\,e^{-2\varphi(w)}\,d\sigma(w) = \langle f, H \rangle_\varphi \qquad \forall f \in \mathcal{F}^2_\varphi.$$
By uniqueness of the Riesz representer, $H(z) = K_\varphi(z, \zeta)$ for all $z \in \mathbb{C}$, so $K_\varphi$ satisfies $|K_\varphi(z, \zeta)| \le C_B e^{\varphi(z) + \varphi(\zeta) - \varepsilon|z - \zeta|}$ with the exact same constants $C_B, \varepsilon$ depending only on $m, M$. $\square$

---

### 2.3 Diagonal lower bound and uniform peak functions (N-07)

```lean
theorem bergmanKernel_diag_lower (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (K : ℂ → ℂ → ℂ), IsBergmanKernel φ K →
        ∀ z : ℂ, c * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).im = 0

theorem exists_uniform_peak {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ z : ℂ, ∃ f : ℂ → ℂ,
      MemFock φ p f ∧ f z = (Real.exp (φ z) : ℂ) ∧ fockNorm φ p f ≤ C
```

**Proof of `bergmanKernel_diag_lower`.**
1. **Reality and extremal characterization:** From `K z z = conj (K z z)`, `(K z z).im = 0`. Moreover, for every $f \in \mathcal{F}^2_\varphi$, applying Cauchy–Schwarz to $f(z) = \langle f, K(\cdot, z) \rangle_\varphi$ and noting $\|K(\cdot, z)\|_{\varphi, 2}^2 = \langle K(\cdot, z), K(\cdot, z) \rangle_\varphi = (K(z, z)).\mathrm{re}$ yields
   $$|f(z)|^2 \le \|f\|_{\varphi, 2}^2\,(K(z, z)).\mathrm{re}.$$
   Thus it suffices to construct, for any $z \in \mathbb{C}$, an entire function $f \in \mathcal{F}^2_\varphi$ with $f(z) = e^{\varphi(z)}$ and $\|f\|_{\varphi, 2} \le A(m, M)$ (then $c := A(m, M)^{-2} > 0$ works).
2. **Smooth mollification & singular Hörmander weight (`BOC.wFun`):**
   Mollify $\varphi$ with $\delta = 1$ (`exists_smooth_mollification`) to get $\psi \in C^\infty(\mathbb{C})$ with $0 \le \psi - \varphi \le M$ and $m \le \mathrm{paperLap}\,\psi \le M$.
   Set $a := 1/m$, $b := 2/m$ ($0 < a < b$), and define the singular weight on $\Omega := \mathbb{C} \setminus \{z\}$:
   $$\tilde\psi(w) := 2\psi(w) + \mathrm{BOC.wFun}\,a\,b\,(w - z).$$
   Recall from `BerndtssonOrtegaCerda/Potential/Radial.lean`:
   - `wFun a b u = log(|u|²) + sFun a b (|u|²)` is $C^\infty$ on $\mathbb{C} \setminus \{0\}$ (`BOC.contDiffOn_wFun`);
   - `wFun a b u ≤ 0` everywhere (`BOC.wFun_nonpos`) and `wFun a b u = 0` for $|u|^2 \ge b$ (`BOC.wFun_eq_zero`);
   - `lap (wFun a b) u = -π · kernel a b u ≥ -1/a = -m` (`BOC.lap_wFun`, `BOC.kernel_le`).
   Therefore, on $\Omega = \mathbb{C} \setminus \{z\}$,
   $$\mathrm{paperLap}\,\tilde\psi(w) = 2\,\mathrm{paperLap}\,\psi(w) + \mathrm{BOC.lap}(\mathrm{wFun}\,a\,b)(w - z) \ge 2m - m = m > 0,$$
   and $e^{-\tilde\psi(w)} = e^{-2\psi(w) - \mathrm{wFun}\,a\,b\,(w - z)} \ge e^{-2\psi(w)}$ everywhere on $\Omega$!
   *(Why `BOC.wFun` instead of $\log|w - z|^2$? Because $\log|w - z|^2 \to +\infty$ at $\infty$, making $e^{-2\psi - \log|w-z|^2}$ smaller than $e^{-2\psi}$ outside $D(z, 1)$; `wFun` vanishes identically outside $D(z, \sqrt{b})$ and stays $\le 0$ everywhere!)*
3. **Local ansatz and Hörmander correction:**
   Apply `BOC.exists_local_holo_approx` to $\psi$ on $D(z, 2) \subset D(z, 3)$ to get $h = 2G$ holomorphic on $D(z, 2)$ with $h(z) = 0$ and $|\psi(w) - \psi(z) - \mathrm{Re}\,h(w)| \le 96 M$ on $D(z, 2)$.
   Fix once and for all a bump $\chi_0 : \mathrm{ContDiffBump}\,(0 : \mathbb{C}) := \langle 1/2, 1, \dots \rangle$ and define $\chi(w) := \chi_0(w - z)$ (so $\chi \equiv 1$ on $\overline{D(z, 1/2)}$, $\mathrm{tsupport}\,\chi = \overline{D(z, 1)} \subset D(z, 2)$ lies strictly inside the holomorphicity disc of $h$, and $\|\bar\partial\chi\|_\infty = \|\bar\partial\chi_0\|_\infty$ is trivially independent of $z$ via `BOC.dbar_comp_sub`). Define
   $$f_0(w) := \chi(w)\,e^{\psi(z) + h(w)} \quad (\text{zero outside } D(z, 2)).$$
   Then $f_0 \in C^\infty_c(\mathbb{C})$ with $\mathrm{tsupport}\,f_0 \subseteq \overline{D(z, 1)}$ (`BOC.contDiff_of_contDiffOn_of_tsupport_subset`), $f_0(z) = e^{\psi(z)}$, $\|f_0\|_{\psi, 2}^2 \le \pi e^{192 M}$, and $g := \bar\partial f_0 = (\bar\partial\chi)\,e^{\psi(z) + h}$ is supported in the annulus $1/2 \le |w - z| \le 1$.
   By `BOC.exists_wFun_ge` with $\eta = 1/2$, there is $C_w(m) \ge 0$ such that $\mathrm{wFun}\,a\,b\,(w - z) \ge -C_w(m)$ for all $|w - z| \ge 1/2$. Hence
   $$\int_{\Omega} |g(w)|^2 e^{-\tilde\psi(w)}\,d\sigma(w) \le e^{C_w(m)} \int_{D(z, 1)} |\bar\partial\chi(w)|^2 e^{2\psi(z) + 2\mathrm{Re}\,h(w) - 2\psi(w)}\,d\sigma(w) \le \pi \|\bar\partial\chi_0\|_\infty^2 e^{C_w(m) + 192 M} =: A_0(m, M).$$
   Apply `BOC.hormander` on $\Omega = \mathbb{C} \setminus \{z\}$ with weight $\tilde\psi$ and $\Lambda \equiv m$: we obtain $v$ solving $\bar\partial v = g$ weakly on $\Omega$ with
   $$\int_{\Omega} |v(w)|^2 e^{-2\psi(w)}\,d\sigma(w) \le \int_{\Omega} |v(w)|^2 e^{-\tilde\psi(w)}\,d\sigma(w) \le \frac{A_0(m, M)}{m}.$$
4. **Removable singularity and $v(z) = 0$:**
   On the punctured disc $D(z, 1/2) \setminus \{z\}$, $\bar\partial v = g = 0$ weakly, so Weyl's lemma (`BOC.IsWeakDbarSol.exists_holomorphic`) gives a holomorphic $V$ on $D(z, 1/2) \setminus \{z\}$ with $v = V$ a.e. there. Because $\psi$ and $s_{a,b}(|w - z|^2)$ are bounded on $D(z, 1/2)$, the bound $\int_{D(z, 1/2)} |V(w)|^2 e^{-\tilde\psi(w)} < \infty$ implies $\int_{D(z, 1/2)} |V(w)|^2 / |w - z|^2\,d\sigma(w) < \infty$. By `BOC.removable_of_lintegral_div_normSq`, $V$ extends holomorphically across $z$ with $V(z) = 0$!
   Meanwhile on $\Omega = \mathbb{C} \setminus \{z\}$, $\bar\partial(f_0 - v) = 0$ weakly, so $f_0 - v$ agrees a.e. with a holomorphic function $F$ on $\mathbb{C} \setminus \{z\}$ that coincides with $f_0 - V$ on $D(z, 1/2) \setminus \{z\}$. Setting $F(z) := e^{\psi(z)}$ makes $F$ entire with $F(z) = e^{\psi(z)}$ and
   $$\|F\|_{\psi, 2} \le \|f_0\|_{\psi, 2} + \|v\|_{\psi, 2} \le \sqrt{\pi} e^{96 M} + \sqrt{A_0(m, M) / m} =: A_1(m, M).$$
   Finally, set $f(w) := e^{\varphi(z) - \psi(z)} F(w)$. Since $\varphi(z) - \psi(z) \le 0$ and $|\varphi - \psi| \le M$, we have $f(z) = e^{\varphi(z)}$ and $\|f\|_{\varphi, 2} \le e^M \|F\|_{\psi, 2} \le e^M A_1(m, M)$. Thus $(K(z, z)).\mathrm{re} \ge e^{-2M} A_1(m, M)^{-2} e^{2\varphi(z)}$. $\square$

**Proof of `exists_uniform_peak` (N-07).**
Obtain $(C_B, \varepsilon)$ and a Bergman kernel $K$ from `theoremB`, and $c > 0$ from `bergmanKernel_diag_lower`. For any $z \in \mathbb{C}$, since $(K(z, z)).\mathrm{re} \ge c e^{2\varphi(z)} > 0$ and $(K(z, z)).\mathrm{im} = 0$, we have $K(z, z) \ne 0$ and $|K(z, z)| \ge c e^{2\varphi(z)}$. Define the normalized Bergman kernel peak function
$$f_z(w) := \frac{K(w, z)}{K(z, z)}\,(e^{\varphi(z)} : \mathbb{C}).$$
1. $f_z$ is entire (since $K(\cdot, z) \in \mathcal{F}^2_\varphi$) and $f_z(z) = e^{\varphi(z)}$.
2. For every $w \in \mathbb{C}$,
   $$|f_z(w)| e^{-\varphi(w)} = \frac{|K(w, z)|}{|K(z, z)|}\,e^{\varphi(z) - \varphi(w)} \le \frac{C_B e^{\varphi(w) + \varphi(z) - \varepsilon|w - z|}}{c e^{2\varphi(z)}}\,e^{\varphi(z) - \varphi(w)} = \frac{C_B}{c}\,e^{-\varepsilon|w - z|}.$$
3. Norm bound uniform in $z$ (and in $p \in [1, \infty]$):
   - If $p = \infty$: $\|f_z\|_{\varphi, \infty} \le \frac{C_B}{c}$.
   - If $1 \le p < \infty$: let $q = p.\mathrm{toReal} \ge 1$. By `BOC.lintegral_comp_norm_sub`,
     $$\int_{\mathbb{C}} e^{-q\varepsilon|w - z|}\,d\sigma(w) = 2\pi \int_0^\infty s e^{-q\varepsilon s}\,ds = \frac{2\pi}{(q\varepsilon)^2} \le \frac{2\pi}{\varepsilon^2}.$$
     Raising to the $(1/q)$-th power gives $\|f_z\|_{\varphi, p} \le \frac{C_B}{c}\,\max\!\big(1, \frac{2\pi}{\varepsilon^2}\big) < \infty$. $\square$

---

### 2.4 Theorem A: Weighted $L^p$ $\bar\partial$-estimate (Christ [4], p. 251, N-06)

```lean
theorem theoremA (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
          eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
            C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume
```

**Detailed proof (unit-square partition + local Cauchy transform + Delin–Berndtsson).**

**Step 0: Smooth reduction.**
Mollify $\varphi$ by `exists_smooth_mollification` with $\delta = 1$ to obtain $\psi \in C^\infty(\mathbb{C})$ with $0 \le \psi - \varphi \le M$ and $m \le \mathrm{paperLap}\,\psi \le M$. Since $e^{-M} \|h e^{-\varphi}\|_p \le \|h e^{-\psi}\|_p \le \|h e^{-\varphi}\|_p$, proving Theorem A for $C^2$ weights $\psi$ with constant $C_0(m, M)$ yields Theorem A for $\varphi$ with constant $e^M C_0(m, M)$. Assume henceforth $\varphi \in C^2(\mathbb{C})$ with $m \le \mathrm{paperLap}\,\varphi \le M$.

**Step 1: $L^1$ weak-solution lemma for `BOC.cauchyTransform`.**
For ANY integrable $F \in L^1(\mathbb{C})$ with bounded support ($\mathrm{tsupport}\,F \subseteq \overline{D(c, R)}$):
- $\mathcal{C}[F](w) = \frac{1}{\pi}\int \frac{F(\zeta)}{w - \zeta}\,d\sigma(\zeta)$ is locally integrable on $\mathbb{C}$: for any compact $K$, Tonelli + `BOC.lintegral_inv_norm_sub_le_of_set` gives integrability of $(w, \zeta) \mapsto F(\zeta)/(w - \zeta)$ on $K \times \mathbb{C}$ with $\int_K |\mathcal{C}[F]| \le \frac{1}{\pi}(2\pi + |K|)\|F\|_{L^1} < \infty$, and `AEStronglyMeasurable.integral_prod_right'` yields `AEStronglyMeasurable (cauchyTransform F) (volume.restrict K)` (no continuity of $F$ needed);
- For every test function $\alpha \in C^\infty_c(\mathbb{C})$, `BOC.integral_mul_cauchyTransform_comm` (which requires only `Integrable F`, NOT continuity of $F$!) and `BOC.pompeiu` ($\mathcal{C}[\bar\partial\alpha] = \alpha$) give
  $$\int \mathcal{C}[F]\,\bar\partial\alpha = -\int F\,\mathcal{C}[\bar\partial\alpha] = -\int F\,\alpha,$$
  so `IsWeakDbarSol univ (cauchyTransform F) F` holds!

**Step 2: Unit-square partition and local Cauchy transform $v_k$.**
Tile $\mathbb{C}$ by the disjoint unit squares $Q_k := [k_1, k_1 + 1) + i[k_2, k_2 + 1)$ for $k = (k_1, k_2) \in \mathbb{Z}^2$, with centers $c_k := (k_1 + 1/2) + i(k_2 + 1/2)$. Note that every $\zeta \in Q_k$ satisfies $|\zeta - c_k| \le \frac{\sqrt{2}}{2} < \frac{3}{4} < 1$, and $|Q_k| = 1$.

Set $f_k := \mathbf{1}_{Q_k} f$ and $A_k := \|f_k e^{-\varphi}\|_{L^p(Q_k)} \in [0, \infty)$. Since $|Q_k| = 1$ and $1 \le p \le \infty$, Hölder's inequality gives
$$\|f_k e^{-\varphi}\|_{L^1(Q_k)} \le A_k \qquad \forall k \in \mathbb{Z}^2.$$
Fix a single smooth radial cutoff $\chi_0 \in C^\infty_c(D(0, 2))$ with $\chi_0 \equiv 1$ on $\overline{D(0, 1)}$ and $0 \le \chi_0 \le 1$, and set $\chi_k(z) := \chi_0(z - c_k)$.

For each $k \in \mathbb{Z}^2$, apply `BOC.exists_local_holo_approx` to $\varphi$ on $D(c_k, 5) \subset D(c_k, 6)$ (radius $5$ will be used in Step 4 to handle $p > 2$!) to obtain $h_k$ holomorphic on $D(c_k, 5)$ with $h_k(c_k) = 0$ and
$$|\varphi(w) - \varphi(c_k) - \mathrm{Re}\,h_k(w)| \le 16 M \cdot 5 \cdot 6 = 480 M =: K_0 \qquad \forall w \in D(c_k, 5).$$
Define $F_k(\zeta) := f_k(\zeta) e^{-h_k(\zeta)} \in L^1(\mathbb{C})$ (supported in $\overline{Q_k} \subset D(c_k, 3/4)$) and define
$$v_k(z) := \begin{cases} \chi_k(z)\,e^{h_k(z)}\,\mathcal{C}[F_k](z) & z \in D(c_k, 2), \\ 0 & z \notin D(c_k, 2). \end{cases}$$
Compute $\bar\partial v_k$ weakly on $\mathbb{C}$: since $\chi_k e^{h_k} \in C^\infty_c(D(c_k, 2))$, $h_k$ is holomorphic on $D(c_k, 5)$, $\bar\partial(\mathcal{C}[F_k]) = F_k$ weakly (Step 1), and $\chi_k \equiv 1$ on $D(c_k, 1) \supset Q_k$, the product rule gives
$$\bar\partial v_k = f_k - g_k, \qquad g_k(z) := -(\bar\partial \chi_k)(z)\,e^{h_k(z)}\,\mathcal{C}[F_k](z).$$
**Crucial smoothing property of $g_k$:**
1. $\bar\partial\chi_k$ is supported in the annulus $1 \le |z - c_k| \le 2$. On this annulus, every $\zeta \in \overline{Q_k}$ has $|\zeta - c_k| \le \frac{\sqrt{2}}{2}$, so $|z - \zeta| \ge 1 - \frac{\sqrt{2}}{2} > \frac{1}{4}$!
2. Hence $\mathrm{tsupport}\,F_k \subseteq \overline{Q_k}$ is disjoint from $\{|z - c_k| > 3/4\}$, so by `BOC.differentiableOn_cauchyTransform`, $\mathcal{C}[F_k]$ is **holomorphic** on a neighborhood of $\mathrm{supp}(\bar\partial\chi_k)$, making $g_k \in C^\infty_c(D(c_k, 2))$!
3. Moreover, for EVERY $z \in D(c_k, 2)$ with $|z - c_k| \ge 1$:
   $$|\mathcal{C}[F_k](z)| \le \frac{4}{\pi} \int_{Q_k} |f_k(\zeta)| e^{-\mathrm{Re}\,h_k(\zeta)}\,d\sigma(\zeta) \le \frac{4}{\pi} e^{K_0 + \varphi(c_k)} \|f_k e^{-\varphi}\|_{L^1(Q_k)} \le \frac{4}{\pi} e^{K_0 + \varphi(c_k)} A_k.$$
   Multiplying by $|\bar\partial\chi_k(z)| e^{\mathrm{Re}\,h_k(z) - \varphi(z)} \le \|\bar\partial\chi_0\|_\infty e^{K_0 - \varphi(c_k)}$ cancels $e^{\pm\varphi(c_k)}$ and gives the **uniform pointwise ($L^\infty$) bound**:
   $$|g_k(z)| e^{-\varphi(z)} \le C_1(M)\,A_k\,\mathbf{1}_{D(c_k, 2)}(z) \qquad \forall z \in \mathbb{C},$$
   where $C_1(M) := \frac{4}{\pi} \|\bar\partial\chi_0\|_\infty e^{2 K_0}$. In particular, even when $p = 1$, $g_k$ lies in $L^2(\mathbb{C}, e^{-2\varphi})$ with $\|g_k\|_{L^2(e^{-2\varphi})} \le 2\sqrt{\pi}\,C_1(M)\,A_k$!

**Step 3: Delin–Berndtsson correction $w_k$ solving $\bar\partial w_k = g_k$.**
Apply `delin_berndtsson_decay` with $r_0 = 2$ to $g_k$ (getting constants $C_{\mathrm{DB}}(m, M), \varepsilon(m, M) > 0$): there exists $w_k$ solving $\bar\partial w_k = g_k$ weakly on $\mathbb{C}$ with
$$\int_{\mathbb{C}} |w_k(z)|^2 e^{-2\varphi(z) + 2\varepsilon|z - c_k|}\,d\sigma(z) \le C_{\mathrm{DB}} \int_{\mathbb{C}} |g_k|^2 e^{-2\varphi}\,d\sigma \le 4\pi C_{\mathrm{DB}} C_1(M)^2\,A_k^2.$$
Set $u_k := v_k + w_k$; then $\bar\partial u_k = (f_k - g_k) + g_k = f_k$ weakly on $\mathbb{C}$.

**Step 4: Pointwise exponential decay of $w_k$ for ALL $z \in \mathbb{C}$ (crucial for $p > 2$ and $p = \infty$!).**
We replace $w_k$ by a single continuous representative (agreeing a.e. with $w_k$) satisfying, for **every** $z \in \mathbb{C}$,
$$|w_k(z)| e^{-\varphi(z)} \le C_2(m, M)\,e^{-\varepsilon|z - c_k|}\,A_k.$$
- **Far region ($\Omega_{\mathrm{far}} := (\overline{D(c_k, 2)})^c$, applying Weyl's lemma once to avoid uncountable null sets):** Since $g_k = 0$ on $\Omega_{\mathrm{far}}$, $\bar\partial w_k = 0$ weakly on $\Omega_{\mathrm{far}}$, so `BOC.IsWeakDbarSol.exists_holomorphic` gives a single holomorphic function $H_k^{\mathrm{far}}$ on $\Omega_{\mathrm{far}}$ agreeing a.e. with $w_k$ there. For every $z$ with $|z - c_k| \ge 3$, $D(z, 1) \subseteq \Omega_{\mathrm{far}}$, and `exists_local_pointwise_bound` ($p = 2, r = 1$) applied to $H_k^{\mathrm{far}}$ on $D(z, 1)$ (using $|w - c_k| \ge |z - c_k| - 1$) gives
  $$|H_k^{\mathrm{far}}(z)| e^{-\varphi(z)} \le C_{\mathrm{pt}}(M) \left(\int_{D(z, 1)} |w_k|^2 e^{-2\varphi}\right)^{1/2} \le C_{\mathrm{pt}}(M) e^\varepsilon \cdot 2\sqrt{\pi C_{\mathrm{DB}}}\,C_1(M)\,e^{-\varepsilon|z - c_k|}\,A_k.$$
- **Near region ($D(c_k, 5)$):** Form the continuous local Cauchy transform of $g_k \in C^\infty_c(D(c_k, 2))$ on $D(c_k, 5)$:
  $$\tilde w_k(z) := e^{h_k(z)}\,\mathcal{C}\big[g_k e^{-h_k}\big](z) \qquad (z \in D(c_k, 5)).$$
  Because $|g_k(\zeta) e^{-h_k(\zeta)}| \le C_1(M) e^{K_0 + \varphi(c_k)} A_k$ on $D(c_k, 2) \subset \overline{D(c_k, 5)}$, `BOC.norm_cauchyTransform_le` ($R = 5$) gives for EVERY $z \in D(c_k, 5)$:
  $$|\tilde w_k(z)| e^{-\varphi(z)} \le e^{K_0 - \varphi(c_k)} \cdot (4 \cdot 5 \cdot C_1(M) e^{K_0 + \varphi(c_k)} A_k) = 20 C_1(M) e^{2 K_0}\,A_k =: C_3(M)\,A_k.$$
  Moreover, $\bar\partial \tilde w_k = g_k = \bar\partial w_k$ weakly on $D(c_k, 5)$ (`BOC.isWeakDbarSol_cauchyTransform`), so `BOC.IsWeakDbarSol.exists_holomorphic` gives a single holomorphic function $H_k^{\mathrm{near}}$ on $D(c_k, 5)$ agreeing a.e. with $w_k - \tilde w_k$ on $D(c_k, 5)$. For every $z \in D(c_k, 3)$, $D(z, 1) \subset D(c_k, 4) \subset D(c_k, 5)$, so `exists_local_pointwise_bound` ($p = 2, r = 1$) applied to $H_k^{\mathrm{near}}$ on $D(z, 1)$ gives
  $$|H_k^{\mathrm{near}}(z)| e^{-\varphi(z)} \le C_{\mathrm{pt}}(M)\big(\|w_k e^{-\varphi}\|_{L^2(D(z, 1))} + \|\tilde w_k e^{-\varphi}\|_{L^2(D(z, 1))}\big) \le C_4(m, M)\,A_k.$$
- **Gluing:** On the overlap $D(c_k, 5) \setminus \overline{D(c_k, 2)}$, both $H_k^{\mathrm{far}}$ and $\tilde w_k + H_k^{\mathrm{near}}$ are continuous and equal $w_k$ a.e., so they coincide identically there and glue to a single continuous representative of $w_k$ on $\mathbb{C}$ satisfying $|w_k(z)| e^{-\varphi(z)} \le C_2(m, M)\,e^{-\varepsilon|z - c_k|}\,A_k$ **everywhere** on $\mathbb{C}$ (using $1 \le e^{3\varepsilon} e^{-\varepsilon|z - c_k|}$ on $D(c_k, 3)$).

**Step 5: Sum $u := v + w := \sum_{k \in \mathbb{Z}^2} v_k + \sum_{k \in \mathbb{Z}^2} w_k$ and estimate in $L^p$ ($1 \le p \le \infty$).**
1. **Local Cauchy part $v = \sum_k v_k$:**
   For each $z \in D(c_k, 2)$ and $\zeta \in Q_k \subset D(c_k, 1)$, we have $|z - \zeta| < 3$ and $e^{\mathrm{Re}\,h_k(z) - \varphi(z)} e^{-\mathrm{Re}\,h_k(\zeta)} \le e^{2 K_0} e^{-\varphi(\zeta)}$. Setting $K_{\mathrm{loc}}(u) := \frac{1}{\pi |u|}\,\mathbf{1}_{D(0, 3)}(u) \in L^1(\mathbb{C})$ (with $\|K_{\mathrm{loc}}\|_{L^1} = \frac{1}{\pi}\cdot 2\pi\cdot 3 = 6$ by `BOC.lintegral_inv_norm_sub_ball`), we have for every $z \in \mathbb{C}$:
   $$\sum_{k \in \mathbb{Z}^2} |v_k(z)| e^{-\varphi(z)} \le e^{2 K_0} \sum_{k \in \mathbb{Z}^2} \int_{Q_k} K_{\mathrm{loc}}(z - \zeta)\,|f(\zeta)| e^{-\varphi(\zeta)}\,d\sigma(\zeta) = e^{2 K_0}\,\big(K_{\mathrm{loc}} * (|f| e^{-\varphi})\big)(z).$$
   By Young's convolution inequality ($L^1 * L^p \to L^p$, proved in 4 lines by Hölder with the finite measure $K_{\mathrm{loc}}(z - \zeta)\,d\sigma(\zeta)$ and Tonelli):
   $$\left\|\left(\sum_k |v_k|\right) e^{-\varphi}\right\|_{L^p(\mathbb{C})} \le 6 e^{2 K_0}\,\|f e^{-\varphi}\|_{L^p(\mathbb{C})} \qquad \forall\, 1 \le p \le \infty.$$
2. **Delin–Berndtsson part $w = \sum_k w_k$:**
   Let $S_\varepsilon := \sup_{z \in \mathbb{C}} \sum_{k \in \mathbb{Z}^2} e^{-\varepsilon|z - c_k|} < \infty$ (depending only on $\varepsilon$). By Step 4, for a.e. $z \in \mathbb{C}$,
   $$\sum_{k \in \mathbb{Z}^2} |w_k(z)| e^{-\varphi(z)} \le C_2(m, M) \sum_{k \in \mathbb{Z}^2} e^{-\varepsilon|z - c_k|}\,A_k.$$
   - If $p = \infty$: $\sup_k A_k \le \|f e^{-\varphi}\|_{L^\infty}$, so $\left\|\left(\sum_k |w_k|\right) e^{-\varphi}\right\|_{L^\infty} \le C_2 S_\varepsilon\,\|f e^{-\varphi}\|_{L^\infty}$.
   - If $1 \le p < \infty$: let $q = p.\mathrm{toReal} \ge 1$. Applying discrete Hölder/Jensen to the measure $e^{-\varepsilon|z - c_k|}$ of total mass $\le S_\varepsilon$ gives
     $$\left(\sum_k e^{-\varepsilon|z - c_k|} A_k\right)^q \le S_\varepsilon^{q - 1} \sum_k e^{-\varepsilon|z - c_k|} A_k^q.$$
     Integrating over $z \in \mathbb{C}$ by Tonelli (with $\int_{\mathbb{C}} e^{-\varepsilon|z - c_k|}\,d\sigma(z) = \frac{2\pi}{\varepsilon^2}$) and using $\sum_k A_k^q = \|f e^{-\varphi}\|_{L^p}^q$ yields
     $$\left\|\left(\sum_k |w_k|\right) e^{-\varphi}\right\|_{L^p} \le C_2 S_\varepsilon \max\!\left(1, \frac{2\pi}{\varepsilon^2}\right) \|f e^{-\varphi}\|_{L^p}.$$
3. **Weak solution $\bar\partial u = f$ on $\mathbb{C}$:**
   From (1) and (2), $\sum_k (|v_k| + |w_k|) e^{-\varphi} \in L^p(\mathbb{C})$, so $u(z) := \sum_k (v_k(z) + w_k(z))$ converges absolutely a.e., satisfies $\|u e^{-\varphi}\|_{L^p} \le C_0(m, M) \|f e^{-\varphi}\|_{L^p}$, and is locally integrable on $\mathbb{C}$ (since $e^\varphi$ is bounded on compacts and $L^p_{\mathrm{loc}} \subseteq L^1_{\mathrm{loc}}$). For any test function $\alpha \in C^\infty_c(\mathbb{C})$, $\sum_k |u_k \bar\partial\alpha| \in L^1(\mathbb{C})$ and $\sum_k |f_k \alpha| \in L^1(\mathbb{C})$, so Dominated Convergence / Fubini swaps $\int$ and $\sum_k$:
   $$\int_{\mathbb{C}} u\,\bar\partial\alpha = \sum_{k \in \mathbb{Z}^2} \int_{\mathbb{C}} u_k\,\bar\partial\alpha = -\sum_{k \in \mathbb{Z}^2} \int_{\mathbb{C}} f_k\,\alpha = -\int_{\mathbb{C}} f\,\alpha.$$
   Hence `IsWeakDbarSol univ u f` holds, with $C = e^M C_0(m, M)$ depending solely on $m$ and $M$! $\square$

---

### 2.5 Bergman projection $P_\varphi$ on $L^p_\varphi$ ($1 \le p \le \infty$)

```lean
def bergmanProj (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)

theorem bergmanProj_projects {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) :
    ∃ C : ℝ≥0, ∀ (p : ℝ≥0∞), 1 ≤ p →
      (∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        MemFock φ p (bergmanProj φ K f) ∧
          fockNorm φ p (bergmanProj φ K f) ≤
            C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume) ∧
      (∀ f : ℂ → ℂ, MemFock φ p f → bergmanProj φ K f = f)
```

**Detailed proof.**
First, by uniqueness of the Bergman kernel (if `IsBergmanKernel φ K₁` and `IsBergmanKernel φ K₂`, then $K_1(z, \zeta) = \int K_2(z, w) K_1(w, \zeta) e^{-2\varphi(w)} = \overline{\int K_1(\zeta, w) K_2(w, z) e^{-2\varphi(w)}} = \overline{K_2(\zeta, z)} = K_2(z, \zeta)$), $K$ coincides with the kernel of `theoremB` and therefore satisfies
$$|K(z, \zeta)| \le C_B e^{\varphi(z) + \varphi(\zeta) - \varepsilon|z - \zeta|} \qquad \forall z, \zeta \in \mathbb{C}$$
with $C_B, \varepsilon > 0$ depending only on $m, M$. Set $C := \big(C_B \cdot \frac{2\pi}{\varepsilon^2}\big).\mathrm{toNNReal}$.

1. **Boundedness of $P_\varphi : L^p_\varphi \to L^p_\varphi$ (`1 ≤ p ≤ ∞`):**
   Let $E_\varepsilon(u) := e^{-\varepsilon|u|} \in L^1(\mathbb{C})$ with $\|E_\varepsilon\|_{L^1} = \frac{2\pi}{\varepsilon^2}$. For every $z \in \mathbb{C}$:
   $$|P_\varphi f(z)| e^{-\varphi(z)} \le \int_{\mathbb{C}} |f(\zeta)|\,|K(z, \zeta)| e^{-\varphi(z) - 2\varphi(\zeta)}\,d\sigma(\zeta) \le C_B \int_{\mathbb{C}} E_\varepsilon(z - \zeta)\,|f(\zeta)| e^{-\varphi(\zeta)}\,d\sigma(\zeta).$$
   - If $p = \infty$: since $|f(\zeta)| e^{-\varphi(\zeta)} \le \|f e^{-\varphi}\|_{L^\infty}$ for a.e. $\zeta$, integrating against $E_\varepsilon(z - \cdot)$ gives $|P_\varphi f(z)| e^{-\varphi(z)} \le C_B \frac{2\pi}{\varepsilon^2} \|f e^{-\varphi}\|_{L^\infty}$ for **every** $z \in \mathbb{C}$. Taking the pointwise supremum `⨆ z` yields `fockNorm φ ∞ (P_φ f) ≤ C * eLpNorm (f · e^{-φ}) ∞ volume`.
   - If $1 \le p < \infty$: let $q = p.\mathrm{toReal} \ge 1$. Applying Hölder's inequality with respect to the finite measure $E_\varepsilon(z - \zeta)\,d\sigma(\zeta)$ (total mass $2\pi/\varepsilon^2$) gives
     $$\big(|P_\varphi f(z)| e^{-\varphi(z)}\big)^q \le C_B^q \left(\frac{2\pi}{\varepsilon^2}\right)^{q - 1} \int_{\mathbb{C}} E_\varepsilon(z - \zeta)\,|f(\zeta)|^q e^{-q\varphi(\zeta)}\,d\sigma(\zeta).$$
     Integrating over $z \in \mathbb{C}$ via Tonelli gives `fockNorm φ p (P_φ f) ≤ C * eLpNorm (f · e^{-φ}) p volume`.

2. **Entireness (`Differentiable ℂ (P_φ f)`):**
   Fix $z_0 \in \mathbb{C}$. For every $\zeta \in \mathbb{C}$, $z \mapsto K(z, \zeta)$ is entire. For any $z \in D(z_0, 1)$, applying Cauchy's derivative estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) on the circle $|w - z| = 1$ (where $|w - z_0| < 2$ and $|w - \zeta| \ge |z_0 - \zeta| - 2$) gives
   $$|\partial_z K(z, \zeta)| \le C_B e^{\sup_{D(z_0, 2)} \varphi + 2\varepsilon}\,e^{\varphi(\zeta) - \varepsilon|z_0 - \zeta|} =: A(z_0)\,e^{\varphi(\zeta) - \varepsilon|z_0 - \zeta|}.$$
   Hence $|f(\zeta)\,\partial_z K(z, \zeta)\,e^{-2\varphi(\zeta)}| \le A(z_0)\,|f(\zeta)| e^{-\varphi(\zeta)} e^{-\varepsilon|z_0 - \zeta|}$, which lies in $L^1(\mathbb{C})$ by Hölder's inequality (since $e^{-\varepsilon|z_0 - \cdot|} \in L^{p'}(\mathbb{C})$ for every conjugate exponent $p' \in [1, \infty]$). Moreover, $\zeta \mapsto \partial_z K(z_0, \zeta)$ is measurable as the pointwise limit of the continuous difference quotients $n(K(z_0 + 1/n, \zeta) - K(z_0, \zeta))$ (using $K(w, \zeta) = \overline{K(\zeta, w)}$ and entireness of $K(\cdot, w)$), giving `AEStronglyMeasurable` for the differentiated integrand. By `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, $P_\varphi f$ is $\mathbb{C}$-differentiable at $z_0$.

3. **Reproducing property $P_\varphi f = f$ for all $f \in \mathcal{F}^p_\varphi$ ($1 \le p \le \infty$):**
   By `lemma1_pointwise`, every $f \in \mathcal{F}^p_\varphi$ satisfies $f \in \mathcal{F}^\infty_\varphi$, so it suffices to prove $P_\varphi f(z_0) = f(z_0)$ for every $f \in \mathcal{F}^\infty_\varphi$ and every $z_0 \in \mathbb{C}$.
   - Mollify $\varphi$ with $\delta = 1$ (`exists_smooth_mollification`) to get smooth $\psi$ with $0 \le \psi - \varphi \le M$ and $m \le \mathrm{paperLap}\,\psi \le M$.
   - For $R > |z_0| + 4$, choose a smooth cutoff $\chi_R(w) := \chi_0(w / R)$ with $\chi_R \equiv 1$ on $D(0, R)$, $\mathrm{supp}(\chi_R) \subseteq D(0, 2R)$, and $|\bar\partial\chi_R| \le C_\chi / R$.
   - The error $g_R := f\,\bar\partial\chi_R$ is supported in the annulus $R \le |w| \le 2R$, where $|g_R(w)| e^{-\varphi(w)} \le \frac{C_\chi}{R}\|f\|_{\varphi, \infty}$. Let $I_R \subseteq \mathbb{Z}^2$ be the finite set of unit-square indices $k$ with $Q_k$ meeting $\{R \le |w| \le 2R\}$; note $\# I_R = O(R^2)$ and every $k \in I_R$ has $|z_0 - c_k| \ge R - |z_0| - 2$.
   - For each $k \in I_R$, apply `delin_berndtsson_decay` (for the smooth weight $\psi$, with $r_0 = 1$, yielding decay rate $\varepsilon_1 > 0$) to $g_{R, k} := \mathbf{1}_{Q_k} g_R$, obtaining $u_{R, k}$ solving $\bar\partial u_{R, k} = g_{R, k}$ weakly on $\mathbb{C}$ with
     $$\int_{\mathbb{C}} |u_{R, k}(w)|^2 e^{-2\varphi(w) + 2\varepsilon_1|w - c_k|}\,d\sigma(w) \le e^{2M} C_{\mathrm{DB}} \int_{Q_k} |g_R|^2 e^{-2\varphi}\,d\sigma \le C_1 R^{-2} \|f\|_{\varphi, \infty}^2.$$
   - Set $u_R := \sum_{k \in I_R} u_{R, k}$ and $F_R := \chi_R f - u_R$. Then $\bar\partial F_R = g_R - g_R = 0$ weakly on $\mathbb{C}$ and $F_R \in L^2(\mathbb{C}, e^{-2\varphi})$, so (after modifying $u_R$ on a null set via Weyl's lemma) $F_R \in \mathcal{F}^2_\varphi$, whence **`P_φ F_R = F_R`** by `hK`!
   - Estimate both $|u_R(z_0)|$ and $|P_\varphi u_R(z_0)|$ as $R \to \infty$, setting $\varepsilon_0 := \min(\varepsilon, \varepsilon_1) > 0$:
     - Each $u_{R, k}$ is holomorphic on $D(z_0, 1)$ (since $D(z_0, 1) \cap Q_k = \emptyset$ for $R > |z_0| + 4$), so `exists_local_pointwise_bound` ($p = 2, r = 1$) gives
       $$|u_{R, k}(z_0)| e^{-\varphi(z_0)} \le C_{\mathrm{pt}} e^{\varepsilon_0} e^{-\varepsilon_0|z_0 - c_k|} \sqrt{C_1}\,R^{-1} \|f\|_{\varphi, \infty}.$$
       Summing over the $O(R^2)$ indices $k \in I_R$ yields $|u_R(z_0)| e^{-\varphi(z_0)} \le C_2 R e^{-\varepsilon_0(R - |z_0| - 2)} \|f\|_{\varphi, \infty} \to 0$.
     - By Theorem B and Cauchy–Schwarz, using $|z_0 - w| + |w - c_k| \ge |z_0 - c_k|$:
       $$|P_\varphi u_{R, k}(z_0)| e^{-\varphi(z_0)} \le C_B \left(\int |u_{R, k}(w)|^2 e^{-2\varphi(w) + 2\varepsilon_0|w - c_k|}\right)^{1/2} \left(\int e^{-2\varepsilon_0|z_0 - w| - 2\varepsilon_0|w - c_k|}\right)^{1/2}$$
       $$\le C_B \sqrt{C_1}\,R^{-1} \|f\|_{\varphi, \infty} \cdot e^{-\frac{\varepsilon_0}{2}|z_0 - c_k|} \left(\int e^{-\varepsilon_0|z_0 - w|}\,d\sigma(w)\right)^{1/2}.$$
       Summing over $k \in I_R$ gives $|P_\varphi u_R(z_0)| e^{-\varphi(z_0)} \le C_3 R e^{-\frac{\varepsilon_0}{2}(R - |z_0| - 2)} \|f\|_{\varphi, \infty} \to 0$.
   - Finally, $\chi_R(z_0) f(z_0) = f(z_0)$ for $R > |z_0|$, and $P_\varphi(\chi_R f)(z_0) \to P_\varphi f(z_0)$ by Dominated Convergence (dominated by $C_B e^{\varphi(z_0)} \|f\|_{\varphi, \infty} e^{-\varepsilon|z_0 - \zeta|} \in L^1(\mathbb{C})$). Therefore
     $$f(z_0) = \lim_{R \to \infty} (\chi_R(z_0) f(z_0) - u_R(z_0)) = \lim_{R \to \infty} F_R(z_0) = \lim_{R \to \infty} \big(P_\varphi(\chi_R f)(z_0) - P_\varphi u_R(z_0)\big) = P_\varphi f(z_0). \quad\square$$

---

### 2.6 Truncated Bergman approximation $f_R = P_\varphi(\mathbf{1}_{D(0, R)} f)$

```lean
theorem bergmanProj_indicator_approx {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {f : ℂ → ℂ} (hf : MemFock φ ∞ f) :
    ∃ C : ℝ≥0, (∀ R : ℝ, 0 < R →
      MemFockZero φ (bergmanProj φ K ((ball 0 R).indicator f)) ∧
      fockNorm φ ∞ (bergmanProj φ K ((ball 0 R).indicator f)) ≤ C * fockNorm φ ∞ f) ∧
      ∀ z : ℂ, Tendsto (fun R : ℝ ↦ bergmanProj φ K ((ball 0 R).indicator f) z) atTop (𝓝 (f z))
```

**Detailed proof.**
Let $C \in \mathbb{R}_{\ge 0}$ be the projection constant from `bergmanProj_projects`, and let $C_B, \varepsilon > 0$ be the Theorem B constants for $K$. For each $R > 0$, set $f_R := P_\varphi(\mathbf{1}_{D(0, R)} f)$.
1. **Holomorphicity and uniform $\mathcal{F}^\infty_\varphi$ bound:** Since $f$ is entire (hence continuous), $\mathbf{1}_{D(0, R)} f$ is measurable and satisfies `eLpNorm ((ball 0 R).indicator f · e^{-φ}) ∞ volume ≤ fockNorm φ ∞ f < ∞`. By `bergmanProj_projects` at $p = \infty$, $f_R \in \mathcal{F}^\infty_\varphi$ and `fockNorm φ ∞ f_R ≤ C * fockNorm φ ∞ f`.
2. **Vanishing at infinity (`MemFockZero φ f_R`):** For every $z \in \mathbb{C}$ with $|z| > R$ and every $\zeta \in D(0, R)$, $|z - \zeta| \ge |z| - R$. By Theorem B,
   $$|f_R(z)| e^{-\varphi(z)} \le C_B \int_{D(0, R)} |f(\zeta)| e^{-\varphi(\zeta)} e^{-\varepsilon|z - \zeta|}\,d\sigma(\zeta) \le C_B\,\|f\|_{\varphi, \infty}\cdot \pi R^2\,e^{-\varepsilon(|z| - R)}.$$
   Since $e^{-\varepsilon(|z| - R)} \to 0$ along `cocompact ℂ`, `MemFockZero φ f_R` holds!
3. **Pointwise convergence $f_R(z) \to f(z)$ as $R \to \infty$:** By `bergmanProj_projects`, $f(z) = P_\varphi f(z)$. Therefore, for every $z \in \mathbb{C}$ and $R > 0$,
   $$|f_R(z) - f(z)| = \left|\int_{\mathbb{C} \setminus D(0, R)} f(\zeta)\,K(z, \zeta)\,e^{-2\varphi(\zeta)}\,d\sigma(\zeta)\right| \le C_B e^{\varphi(z)} \|f\|_{\varphi, \infty} \int_{|\zeta| \ge R} e^{-\varepsilon|z - \zeta|}\,d\sigma(\zeta).$$
   For $R > |z|$, every $\zeta$ with $|\zeta| \ge R$ has $|z - \zeta| \ge R - |z|$, so polar coordinates around $z$ give $\int_{|\zeta| \ge R} e^{-\varepsilon|z - \zeta|}\,d\sigma(\zeta) \le 2\pi \int_{R - |z|}^\infty s e^{-\varepsilon s}\,ds \to 0$ as $R \to \infty$ (or directly via `tendsto_integral_filter_of_dominated_convergence`). $\square$

---

### 2.7 Hahn–Banach $\ell^1$ reproducing formula and `IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ` (N-11)

```lean
theorem exists_l1_reproducing_of_isSamplingZero {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)
    {C : ℝ≥0} (hS : ∀ f : ℂ → ℂ, MemFockZero φ f → fockNorm φ ∞ f ≤ C * seqNorm φ ∞ Γ f) :
    ∀ z : ℂ, ∃ g : Γ → ℂ,
      (∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≤ C ∧
      ∀ f : ℂ → ℂ, MemFock φ ∞ f →
        f z * (Real.exp (-φ z) : ℂ) = ∑' γ : Γ, g γ * f γ * (Real.exp (-φ γ) : ℂ)

theorem isSampling_top_iff_zero {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ) :
    IsSampling φ ∞ Γ ↔ IsSamplingZero φ Γ
```

#### Note on the Local-Finiteness Hypothesis `hfin` (resolved from blueprint audit)

Without the local-finiteness hypothesis `hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite`, the sharp-constant `ℓ¹` reproducing formula would be false for non-discrete `Γ`:

**Explicit 5-line counterexample:**
Take $\varphi(z) := |z|^2$ (`IsBoundedLapWeight φ volume 1 1`), $\Gamma := \{w \in \mathbb{C} : |w| \ge 1\}$, $C := e$ (`Real.toNNReal (Real.exp 1)`), and $z := 0$.
1. **Hypothesis `hS` holds with exact constant $C = e$:** For any $f \in \mathcal{F}^{\infty, 0}_\varphi$ and any $w \in \mathbb{C}$:
   - if $|w| \ge 1$, then $w \in \Gamma$ so $|f(w)| e^{-|w|^2} \le \|f|\Gamma\|_{\varphi, \infty} \le e\|f|\Gamma\|_{\varphi, \infty}$;
   - if $|w| < 1$, then by the Maximum Modulus Principle on $\overline{D(0, 1)}$, $|f(w)| e^{-|w|^2} \le |f(w)| \le \max_{|\zeta| = 1} |f(\zeta)| = e \max_{|\zeta| = 1} |f(\zeta)| e^{-|\zeta|^2} \le e \|f|\Gamma\|_{\varphi, \infty}$.
2. **Negation of the conclusion at $z = 0$:** Suppose $g : \Gamma \to \mathbb{C}$ satisfies $\sum_{\gamma \in \Gamma} |g(\gamma)| \le e$ and $f(0) = \sum_{\gamma \in \Gamma} g(\gamma) f(\gamma) e^{-|\gamma|^2}$ for all $f \in \mathcal{F}^\infty_\varphi$.
   - Testing $f \equiv 1 \in \mathcal{F}^\infty_\varphi$ gives
     $$1 = \mathrm{Re}\sum_{\gamma \in \Gamma} g(\gamma) e^{-|\gamma|^2} \le \sum_{\gamma \in \Gamma} |g(\gamma)| e^{-|\gamma|^2} \le e^{-1} \sum_{\gamma \in \Gamma} |g(\gamma)| \le 1.$$
     Equality forces: $g(\gamma) = 0$ whenever $|\gamma| > 1$, $g(\gamma) \in [0, \infty)$ for all $\gamma \in \Gamma$, and $\sum_{|\gamma| = 1} e^{-1} g(\gamma) = 1$.
   - Since $\sum |g(\gamma)| = e > 0$, pick $\gamma_0 \in \Gamma$ with $|\gamma_0| = 1$ and $p_0 := e^{-1} g(\gamma_0) > 0$.
   - Consider the polynomials $h_k(w) := \big(\frac{1 + \overline{\gamma_0} w}{2}\big)^k \in \mathcal{F}^\infty_\varphi$ ($k \ge 1$). For $|\gamma| = 1$, $|h_k(\gamma)| \le 1$, $h_k(\gamma_0) = 1$, and $h_k(\gamma) \to 0$ for all $\gamma \ne \gamma_0$. Applying the reproducing formula to $h_k$ and taking $k \to \infty$ by Dominated Convergence yields
     $$0 = \lim_{k \to \infty} \frac{1}{2^k} = \lim_{k \to \infty} h_k(0) = \lim_{k \to \infty} \sum_{|\gamma| = 1} e^{-1} g(\gamma)\,h_k(\gamma) = e^{-1} g(\gamma_0) = p_0 > 0,$$
     contradiction!

**Why this happens and why `hfin` is included in `BergmanAndDbar.lean`:**
For a general (possibly non-discrete) set $\Gamma \subseteq \mathbb{C}$, the weighted restriction map $f \mapsto (f(\gamma) e^{-\varphi(\gamma)})_{\gamma \in \Gamma}$ maps $\mathcal{F}^{\infty, 0}_\varphi$ into $C_0(\overline{\Gamma})$—whose dual is the space of Radon measures on $\overline{\Gamma}$ (allowing continuous measures like $\frac{d\theta}{2\pi}$ on $S^1$)—and **not** into $c_0(\Gamma_{\mathrm{discrete}})$ (whose dual is $\ell^1(\Gamma)$). Adding the local-finiteness hypothesis `(hfin : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite)` (which is satisfied by every finite union of uniformly separated sequences, matching Proposition 4 in M08, cf. NOTEBOOK N-17) makes the exact bound $\sum_{\gamma \in \Gamma} |g(\gamma)| \le C$ true.

---

#### Proof of `exists_l1_reproducing_of_isSamplingZero` (under Fix A: `∀ R, (Γ ∩ ball 0 R).Finite`, in particular `IsSeparated Γ`)

Fix $z \in \mathbb{C}$.
1. **Embedding $\mathcal{F}^{\infty, 0}_\varphi$ into $c_0(\Gamma)$:**
   Let $c_0(\Gamma)$ be the closed subspace of $\ell^\infty(\Gamma) = \{a : \Gamma \to \mathbb{C} \mid \sup_\gamma |a(\gamma)| < \infty\}$ consisting of functions tending to $0$ along the `Filter.cofinite` filter on $\Gamma$ (with the $\sup$-norm $\|a\|_\infty$).
   For every $f \in \mathcal{F}^{\infty, 0}_\varphi$, define $R_0(f) : \Gamma \to \mathbb{C}$ by $R_0(f)(\gamma) := f(\gamma) e^{-\varphi(\gamma)}$. Because $|f(w)| e^{-\varphi(w)} \to 0$ along `cocompact ℂ`, for every $\tau > 0$ there is $R > 0$ such that $|f(w)| e^{-\varphi(w)} < \tau$ for all $w \notin D(0, R)$. Since $\Gamma \cap D(0, R)$ is **finite**, $\{\gamma \in \Gamma : |R_0(f)(\gamma)| \ge \tau\}$ is finite! Hence $R_0(f) \in c_0(\Gamma)$, and $\|R_0(f)\|_\infty = (\mathrm{seqNorm}\,\varphi\,\infty\,\Gamma\,f).\mathrm{toReal}$.
2. **Hahn–Banach extension on $c_0(\Gamma)$:**
   Let $V := \mathrm{range}(R_0) \subseteq c_0(\Gamma)$. By `hS`, if $R_0(f) = 0$ then $\|f\|_{\varphi, \infty} \le C \cdot 0 = 0$, so $f = 0$; hence $\Lambda_0(R_0(f)) := f(z) e^{-\varphi(z)}$ is a well-defined $\mathbb{C}$-linear functional on $V$ satisfying
   $$|\Lambda_0(R_0(f))| = |f(z)| e^{-\varphi(z)} \le (\mathrm{fockNorm}\,\varphi\,\infty\,f).\mathrm{toReal} \le C\,\|R_0(f)\|_\infty.$$
   By the Hahn–Banach theorem (`exists_extension_norm_eq`), $\Lambda_0$ extends to a bounded linear functional $\Lambda \in (c_0(\Gamma))^*$ with $\|\Lambda\|_{\mathrm{op}} \le C$.
3. **Riesz identification $(c_0(\Gamma))^* \cong \ell^1(\Gamma)$:**
   For each $\gamma \in \Gamma$, let $e_\gamma \in c_0(\Gamma)$ be the Kronecker indicator of $\gamma$, and define $g(\gamma) := \Lambda(e_\gamma)$.
   - For any finite subset $F \subseteq \Gamma$, let $u_F := \sum_{\gamma \in F} \mathrm{sgn}(\overline{g(\gamma)})\,e_\gamma \in c_0(\Gamma)$ (where $\mathrm{sgn}(w) = w/|w|$ for $w \ne 0$ and $0$ for $w = 0$). Then $\|u_F\|_\infty \le 1$, so
     $$\sum_{\gamma \in F} |g(\gamma)| = \Lambda(u_F) \le \|\Lambda\|_{\mathrm{op}} \|u_F\|_\infty \le C.$$
     Taking the supremum over all finite $F \subseteq \Gamma$ gives $\sum'_{\gamma : \Gamma} \mathrm{ofReal}\|g(\gamma)\| \le C$.
   - For every $a \in c_0(\Gamma)$, the finite partial sums $\sum_{\gamma \in F} a(\gamma) e_\gamma$ converge to $a$ in the $\sup$-norm of $c_0(\Gamma)$ along the directed set of finite subsets $F$ of $\Gamma$ (precisely because $a \to 0$ along `cofinite`!). By continuity of $\Lambda$:
     $$\Lambda(a) = \sum'_{\gamma : \Gamma} g(\gamma)\,a(\gamma) \qquad \forall a \in c_0(\Gamma).$$
   In particular, for every $f \in \mathcal{F}^{\infty, 0}_\varphi$:
   $$f(z) e^{-\varphi(z)} = \sum'_{\gamma : \Gamma} g(\gamma)\,f(\gamma) e^{-\varphi(\gamma)}.$$
4. **Extension from $\mathcal{F}^{\infty, 0}_\varphi$ to ALL $f \in \mathcal{F}^\infty_\varphi$ via $f_R = P_\varphi(\mathbf{1}_{D(0, R)} f)$ (N-11 item 5):**
   Let $K$ be the Bergman kernel from `theoremB`, and for any $f \in \mathcal{F}^\infty_\varphi$ and $n \in \mathbb{N}$ ($n \ge 1$), set $f_n := P_\varphi(\mathbf{1}_{D(0, n)} f)$. By `bergmanProj_indicator_approx`:
   - $f_n \in \mathcal{F}^{\infty, 0}_\varphi$, so Step 3 applies to every $f_n$:
     $$f_n(z) e^{-\varphi(z)} = \sum'_{\gamma : \Gamma} g(\gamma)\,f_n(\gamma) e^{-\varphi(\gamma)};$$
   - $\|f_n\|_{\varphi, \infty} \le C_0 \|f\|_{\varphi, \infty}$ uniformly in $n$, so each term is dominated uniformly in $n$ by
     $$|g(\gamma)\,f_n(\gamma) e^{-\varphi(\gamma)}| \le C_0 \|f\|_{\varphi, \infty}\,|g(\gamma)| \in \ell^1(\Gamma);$$
   - $f_n(w) \to f(w)$ pointwise for every $w \in \mathbb{C}$ (in particular at $z$ and at every $\gamma \in \Gamma$).
   By the Dominated Convergence Theorem for sums (counting measure on $\Gamma$), passing to $n \to \infty$ gives
   $$f(z) e^{-\varphi(z)} = \sum'_{\gamma : \Gamma} g(\gamma)\,f(\gamma) e^{-\varphi(\gamma)} \qquad \forall f \in \mathcal{F}^\infty_\varphi. \quad\square$$

---

#### Proof of `isSampling_top_iff_zero` (unconditionally TRUE for ALL $\Gamma \subseteq \mathbb{C}$!)

- **($\Rightarrow$):** Immediate, because every $f \in \mathcal{F}^{\infty, 0}_\varphi$ satisfies `MemFock φ ∞ f`.
- **($\Leftarrow$):** Suppose `IsSamplingZero φ Γ`, with constant $C > 0$: $\|f\|_{\varphi, \infty} \le C \|f|\Gamma\|_{\varphi, \infty}$ for all $f \in \mathcal{F}^{\infty, 0}_\varphi$.
  1. **Pass to a maximal $\delta$-separated subset $\Gamma' \subseteq \Gamma$:**
     Let $C_1 = C_1(M) > 0$ be the constant from `lemma1_lipschitz M 1` (M02). Set $\delta := \min\big(1, \frac{1}{2 C C_1}\big) > 0$. By Zorn's lemma (`zorn_subset_nonempty`), pick a maximal $\delta$-separated subset $\Gamma' \subseteq \Gamma$.
     By maximality, for every $\gamma \in \Gamma$ there exists $\gamma' \in \Gamma'$ with $\mathrm{dist}(\gamma, \gamma') < \delta \le 1$. Applying `lemma1_lipschitz` ($r = 1$) to any $f \in \mathcal{F}^{\infty, 0}_\varphi$:
     $$|f(\gamma)| e^{-\varphi(\gamma)} \le |f(\gamma')| e^{-\varphi(\gamma')} + C_1 \delta \|f\|_{\varphi, \infty} \le \|f|\Gamma'\|_{\varphi, \infty} + \frac{1}{2C}\|f\|_{\varphi, \infty}.$$
     Taking $\sup_{\gamma \in \Gamma}$ and substituting into $\|f\|_{\varphi, \infty} \le C \|f|\Gamma\|_{\varphi, \infty}$ gives $\|f\|_{\varphi, \infty} \le C\|f|\Gamma'\|_{\varphi, \infty} + \frac{1}{2}\|f\|_{\varphi, \infty}$, so
     $$\|f\|_{\varphi, \infty} \le (2 C)\,\|f|\Gamma'\|_{\varphi, \infty} \qquad \forall f \in \mathcal{F}^{\infty, 0}_\varphi.$$
  2. **Apply the discrete Hahn–Banach + $f_R$ proof on $\Gamma'$:**
     Because $\Gamma'$ is $\delta$-separated, $\Gamma' \cap D(0, R)$ is finite for every $R > 0$ (`BOC.IsSeparated.finite_inter_ball`). Hence the proof of `exists_l1_reproducing_of_isSamplingZero` (Fix A) applies cleanly to $\Gamma'$ with constant $2 C$: for every $z \in \mathbb{C}$, there exists $g_z : \Gamma' \to \mathbb{C}$ with $\sum'_{\gamma' : \Gamma'} |g_z(\gamma')| \le 2 C$ such that for EVERY $f \in \mathcal{F}^\infty_\varphi$,
     $$f(z) e^{-\varphi(z)} = \sum'_{\gamma' : \Gamma'} g_z(\gamma')\,f(\gamma') e^{-\varphi(\gamma')}.$$
  3. **Conclude `IsSampling φ ∞ Γ`:** For every $f \in \mathcal{F}^\infty_\varphi$ and every $z \in \mathbb{C}$,
     $$|f(z)| e^{-\varphi(z)} \le \left(\sum'_{\gamma' : \Gamma'} |g_z(\gamma')|\right) \|f|\Gamma'\|_{\varphi, \infty} \le (2 C)\,\|f|\Gamma'\|_{\varphi, \infty} \le (2 C)\,\|f|\Gamma\|_{\varphi, \infty}.$$
     Taking `⨆ z` yields `fockNorm φ ∞ f ≤ (2 * C) * seqNorm φ ∞ Γ f` (and the `p ≠ ∞` branch of `IsSampling` is vacuous at $p = \infty$). $\square$
