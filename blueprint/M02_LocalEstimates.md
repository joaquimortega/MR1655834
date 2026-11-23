# M02 — Local Holomorphic Approximation, Lemma 1, Plancherel–Pólya, and Completeness (`BeurlingDensity.LocalEstimates`)

- **Lean file:** `BeurlingDensity/LocalEstimates.lean`
- **Namespace:** `BD`
- **Paper reference:** §3, Lemma 1 and eqs. (3.1)–(3.4) (pp. 252–253).
- **Notebook cross-references:**
  - **N-04** (erratum in Lemma 1: gradient bound false for $0 < r < 1$, missing factor $2$ in $|\nabla g| = 2|\partial_z g|$, missing $e^{\varphi(z)}$ in Cauchy estimate, variable slip in (3.2), $p = \infty$ case, and local $L^p$ norm needed for (3.4));
  - **N-19** (the complex local perturbation estimate `exists_local_complex_perturbation` introduced here repairs Lemma 6 and §6 in M09–M10).

---

## 1. Dependencies

| Source | Declarations used | Role |
|---|---|---|
| `BD` (M00: `Defs.lean`) | `paperLap`, `fockNorm`, `MemFock`, `seqNorm`, `IsBoundedLapWeight`, `IsSeparated`, `IsFiniteUnionSeparated` | Weighted spaces and separation predicates |
| `BD` (M01: `Regularization.lean`) | `paperLap_eq_boc_lap`, `isBoundedLapWeight_of_contDiff`, `exists_smooth_mollification`, `fockNorm_le_of_abs_sub_le` | Smooth approximation $\psi_\delta \to \varphi$ with $0 \le \psi_\delta - \varphi \le M\delta^2$ and $m \le \Delta\psi_\delta \le M$ |
| `BOC` (`BerndtssonOrtegaCerda.Complex.LocalApprox`, `Pompeiu`, `Weyl`, `Wirtinger`) | `BOC.exists_local_holo_approx`, `BOC.cauchyTransform`, `BOC.continuous_cauchyTransform`, `BOC.norm_cauchyTransform_le`, `BOC.isWeakDbarSol_cauchyTransform`, `BOC.differentiableOn_of_isWeakDbarSol_zero`, `BOC.isWeakDbarSol_of_contDiffOn`, `BOC.dbar_dz_cplx`, `BOC.fderiv_real_eq_two_re_dz`, `BOC.continuousOn_lap` | Local holomorphic approximation $h$ with both value and gradient bounds |
| `BOC` (`BerndtssonOrtegaCerda.Calculus.Polar`) | `BOC.setIntegral_ball_eq_intervalIntegral_circleAverage`, `BOC.lintegral_comp_normSq_sub`, `BOC.volume_ball_complex` | Integrating circle averages over balls; Gaussian $L^p$ integral in counterexample |
| `BOC` (`BerndtssonOrtegaCerda.Geometry.Separated`) | `BOC.pairwiseDisjoint_ball_of_sep`, `BOC.IsSeparated.countable`, `BOC.IsSeparated.exists_tsum_lintegral_ball_le` | Disjoint-ball and bounded-overlap summation for Plancherel–Pólya (3.3) and oscillation sum (3.4) |
| Mathlib | `ContDiffBump`, `DifferentiableOn.isExactOn_ball`, `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, `DiffContOnCl.circleAverage`, `Real.norm_circleAverage_le_circleAverage_norm`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `eLpNorm_add_le`, `lintegral_liminf_le`, `TendstoLocallyUniformlyOn.differentiableOn`, `ArzelaAscoli` / compact metric sequential compactness | Primitives on balls, MVT, Cauchy mean value and derivative bounds, Hölder, Fatou, Weierstrass, Montel |

---

## 2. Detailed Proofs

### 2.1 Local holomorphic approximation with derivative bound

```lean
theorem exists_local_holo_approx_deriv {φ : ℂ → ℝ} {a : ℂ} {R R' M : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hφ : ContDiffOn ℝ 2 φ (ball a R'))
    (hM : ∀ z ∈ ball a R', |paperLap φ z| ≤ M) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball a R) ∧ h a = 0 ∧
      (∀ z ∈ ball a R, |φ z - φ a - (h z).re| ≤ 32 * M * R * R') ∧
      (∀ z ∈ ball a R, ‖fderiv ℝ (fun w ↦ φ w - (h w).re) z‖ ≤ 16 * M * R')
```

**Detailed proof.**
Note that $0 \le |\mathrm{paperLap}\,\varphi(a)| \le M$. Set $R_2 := (R + R')/2$, so $R < R_2 < R'$. We follow the Cauchy-transform construction inside `BOC.exists_local_holo_approx` (which proves the value bound for $G = h/2$, and in fact already proves the derivative bound internally before discarding it):

1. **Cut-off and Cauchy transform:** Let $\chi : \mathrm{ContDiffBump}\,a := \langle R, R_2, hR, R < R_2 \rangle$, so $\chi \in C^\infty_c(\mathbb{C})$, $\chi \equiv 1$ on $\overline{D(a, R)}$, $\mathrm{tsupport}\,\chi \subseteq \overline{D(a, R_2)} \subset D(a, R')$, and $0 \le \chi \le 1$. Set
   $$f(z) := (\mathrm{paperLap}\,\varphi(z) : \mathbb{C})\cdot (\chi(z) : \mathbb{C}).$$
   Then $f$ is continuous with compact support in $\overline{D(a, R_2)}$, $|f(z)| \le M$ everywhere, and $f = \mathrm{paperLap}\,\varphi$ on $D(a, R)$. Let $T := \mathrm{BOC.cauchyTransform}\,f$. By `BOC.continuous_cauchyTransform`, `BOC.norm_cauchyTransform_le`, and `BOC.isWeakDbarSol_cauchyTransform`:
   - $T$ is continuous on $\mathbb{C}$;
   - $|T(z)| \le 4 M R_2 \le 4 M R'$ for every $z \in D(a, R) \subset \overline{D(a, R_2)}$;
   - $\bar\partial T = f$ weakly on $\mathbb{C}$.
2. **Holomorphic primitive $G$:** Set $K := \mathrm{BOC.dz}(\mathrm{BOC.cplx}\,\varphi) - T$. On $D(a, R)$, $\varphi$ is $C^2$, so `BOC.dz (BOC.cplx φ)` is $C^1$ with $\bar\partial(\partial\varphi) = \mathrm{paperLap}\,\varphi = f$ (`BOC.dbar_dz_cplx`). Hence $\bar\partial K = 0$ weakly on $D(a, R)$ (`BOC.isWeakDbarSol_of_contDiffOn`, `IsWeakDbarSol.sub`), and $K$ is continuous on $D(a, R)$. By Weyl's lemma (`BOC.differentiableOn_of_isWeakDbarSol_zero`), $K$ is holomorphic on $D(a, R)$.
   Since $D(a, R)$ is a ball, `DifferentiableOn.isExactOn_ball` gives a holomorphic primitive $G$ on $D(a, R)$ with $G(a) = 0$ and $G'(z) = K(z)$ on $D(a, R)$.
3. **Define $h := 2 G$:** Then $h$ is holomorphic on $D(a, R)$ and $h(a) = 0$. Set $F(w) := \varphi(w) - \mathrm{Re}\,h(w) = \varphi(w) - 2\,\mathrm{Re}\,G(w)$.
4. **Exact Fréchet derivative of $F$:** For every $z \in D(a, R)$ and every direction $v \in \mathbb{C}$, by `BOC.fderiv_real_eq_two_re_dz` and $D(2\mathrm{Re}\,G)(z)(v) = 2\,\mathrm{Re}(G'(z)\,v) = 2\,\mathrm{Re}(K(z)\,v)$:
   $$DF(z)(v) = 2\,\mathrm{Re}(\partial\varphi(z)\,v) - 2\,\mathrm{Re}((\partial\varphi(z) - T(z))\,v) = 2\,\mathrm{Re}(T(z)\,v).$$
   Therefore, for every $z \in D(a, R)$,
   $$|DF(z)(v)| \le 2 |T(z)| |v| \le 8 M R_2 |v| \le 8 M R' |v| \le 16 M R' |v|,$$
   giving $\|DF(z)\|_{\mathrm{op}} \le 8 M R' \le 16 M R'$.
5. **Value bound via Mean Value Theorem:** By `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` on the convex ball $D(a, R)$, for every $z \in D(a, R)$,
   $$|\varphi(z) - \varphi(a) - \mathrm{Re}\,h(z)| = |F(z) - F(a)| \le (8 M R')\,|z - a| \le 8 M R R' \le 32 M R R'. \quad\square$$

---

### 2.2 Local pointwise estimate and Lemma 1 (pointwise)

```lean
theorem exists_local_pointwise_bound (M r : ℝ) (hM : 0 < M) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a r) →
        ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
          ENNReal.ofReal C *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (ball a r))

theorem lemma1_pointwise (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ p f
```

**Proof of `exists_local_pointwise_bound`.**
We produce $C = \max(1, (\pi r^2)^{-1}) e^{34 M} > 0$, independent of $p \in [1, \infty)$, $\varphi, \mu, m, a, f$:
1. **Smooth mollification:** Apply `exists_smooth_mollification` (M01) with $\delta = 1$ to get $\psi \in C^\infty(\mathbb{C})$ with $0 \le \psi - \varphi \le M$ and $m \le \mathrm{paperLap}\,\psi \le M$ (so $|\mathrm{paperLap}\,\psi| \le M$).
2. **Local holomorphic approximation:** Apply `BOC.exists_local_holo_approx` to $\psi$ on $D(a, r) \subset D(a, 2)$ (since $r \le 1 < 2$). Setting $h := 2 G$, we obtain $h$ holomorphic on $D(a, r)$ with $h(a) = 0$ and
   $$|\psi(w) - \psi(a) - \mathrm{Re}\,h(w)| \le 16 M r \cdot 2 \le 32 M \qquad \forall w \in D(a, r).$$
   Combining with $|\varphi - \psi| \le M$ at both $w$ and $a$:
   $$|\varphi(w) - \varphi(a) - \mathrm{Re}\,h(w)| \le 34 M \qquad \forall w \in D(a, r).$$
3. **Mean-value inequality on $D(a, r)$:** Consider $g(w) := f(w) e^{-h(w)}$, holomorphic on $D(a, r)$ with $g(a) = f(a)$. For every $0 < s < r$, `DiffContOnCl.circleAverage` and `Real.norm_circleAverage_le_circleAverage_norm` yield
   $$|f(a)| = |g(a)| = \left|\mathrm{circleAverage}\,g\,a\,s\right| \le \mathrm{circleAverage}\,|g|\,a\,s.$$
   Multiplying by $2\pi s$ and integrating over $s \in (0, r)$ via `BOC.setIntegral_ball_eq_intervalIntegral_circleAverage` (in `lintegral` form, so we don't even need to assume $g \in L^1(D(a, r))$ a priori—simply apply `BOC.lintegral_ball_eq_lintegral_circle` as in `BOC.norm_sq_le_lintegral_ball`!):
   $$\mathrm{ofReal}(\pi r^2 |f(a)|) \le \int^-_{D(a, r)} \mathrm{ofReal}(|g(w)|)\,d\sigma(w).$$
4. **Hölder ($L^1 \to L^p$) uniformly in $p \in [1, \infty)$:** On the finite measure space $\nu_0 := \mathrm{volume.restrict}(D(a, r))$ of total measure $\pi r^2$, `eLpNorm_le_eLpNorm_mul_rpow_measure_univ` (with $1 \le p < \infty$, $q := p.\mathrm{toReal} \ge 1$) gives
   $$\int^-_{D(a, r)} \|g(w)\|_e\,d\sigma(w) = \|g\|_{L^1(\nu_0)} \le \|g\|_{L^p(\nu_0)} \cdot (\pi r^2)^{1 - 1/q}.$$
   Dividing by $\pi r^2$ gives
   $$\mathrm{ofReal}(|f(a)|) \le \mathrm{ofReal}\!\left((\pi r^2)^{-1/q}\right) \|g\|_{L^p(\nu_0)}.$$
   Since $0 < 1/q \le 1$, we have $(\pi r^2)^{-1/q} \le \max(1, (\pi r^2)^{-1})$ for **all** $1 \le p < \infty$!
5. **Re-inserting the weight:** For all $w \in D(a, r)$,
   $$|g(w)| e^{-\varphi(a)} = |f(w)| e^{-\mathrm{Re}\,h(w) - \varphi(a)} \le e^{34 M} |f(w)| e^{-\varphi(w)}.$$
   Multiplying Step 4 by $\mathrm{ofReal}(e^{-\varphi(a)})$ and applying `eLpNorm_mono_eNorm` gives
   $$\mathrm{ofReal}(|f(a)| e^{-\varphi(a)}) \le \mathrm{ofReal}\!\big(\max(1, (\pi r^2)^{-1}) e^{34 M}\big)\,\|f e^{-\varphi}\|_{L^p(D(a, r))}. \quad\square$$

**Proof of `lemma1_pointwise` (N-04 item 5).**
Let $C_1 > 0$ be the constant from `exists_local_pointwise_bound M 1 hM one_pos le_rfl`, and set $C := \max(C_1, 1)$.
- If $p = \infty$: directly from the definition of `fockNorm φ ∞ f = ⨆ w, ofReal (‖f w‖ * exp (-φ w))`, we have $\mathrm{ofReal}(|f(z)| e^{-\varphi(z)}) \le 1 \cdot \mathrm{fockNorm}\,\varphi\,\infty\,f \le \mathrm{ofReal}(C)\,\mathrm{fockNorm}\,\varphi\,\infty\,f$.
- If $1 \le p < \infty$: apply `exists_local_pointwise_bound` on $D(z, 1)$ and use monotonicity of `eLpNorm` under `volume.restrict (ball z 1) ≤ volume`. $\square$

---

### 2.3 Local complex perturbation bound (engine for Lemma 1 and repaired Lemma 6, N-19)

```lean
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
                   (volume.restrict (ball a 2))))
```

**Detailed proof.**
We take $C := 2 e^{192 M} > 0$. Fix $\varphi \in C^2(\mathbb{C})$ with $|\mathrm{paperLap}\,\varphi| \le M$ everywhere, and fix $a \in \mathbb{C}$.
1. **Construct $h$:** Apply `BOC.exists_local_holo_approx` on $D(a, 2) \subset D(a, 3)$ ($R = 2, R' = 3$). This gives $G$ holomorphic on $D(a, 2)$ with $G(a) = 0$ and $|\varphi(w) - \varphi(a) - 2\,\mathrm{Re}\,G(w)| \le 16 M \cdot 2 \cdot 3 = 96 M$. Set $h := 2 G$; then $h$ is holomorphic on $D(a, 2)$, $h(a) = 0$, and $|\varphi(w) - \varphi(a) - \mathrm{Re}\,h(w)| \le 96 M$ on $D(a, 2)$.
2. **Factor out $e^{h}$:** Fix $1 \le p \le \infty$, $f$ holomorphic on $D(a, 2)$, and let $N_p$ denote the `if p = ∞ then ... else ...` norm expression on $D(a, 2)$. If $N_p = \infty$ and $w \ne a$, the RHS is $\infty$ and the inequality is trivial; if $w = a$, the LHS is $0$ (since $h(a) = 0$). Assume therefore $N_p < \infty$ and set $B := N_p.\mathrm{toReal} \ge 0$.
   Define $F(\zeta) := f(\zeta) e^{-h(\zeta)}$, holomorphic on $D(a, 2)$, with $F(a) = f(a)$. Note that for all $\zeta \in D(a, 2)$,
   $$|F(\zeta)| e^{-\varphi(a)} = |f(\zeta)| e^{-\mathrm{Re}\,h(\zeta) - \varphi(a)} \le e^{96 M} |f(\zeta)| e^{-\varphi(\zeta)}.$$
3. **Uniform sup bound on $F$ over $\overline{D(a, 1)}$:** Take any $\zeta \in \overline{D(a, 1)}$.
   - If $p = \infty$: $|F(\zeta)| e^{-\varphi(a)} \le e^{96 M} |f(\zeta)| e^{-\varphi(\zeta)} \le e^{96 M} B$.
   - If $1 \le p < \infty$: the open disc $D(\zeta, 1)$ satisfies $D(\zeta, 1) \subseteq D(a, 2)$ and has area $\pi > 1$. Applying the unweighted mean-value + Hölder inequality on $D(\zeta, 1)$ (as in Step 3–4 of `exists_local_pointwise_bound`, noting $\pi^{-1/p} \le 1$ since $\pi > 1$):
     $$|F(\zeta)| \le \pi^{-1/p} \|F\|_{L^p(D(\zeta, 1))} \le \|F\|_{L^p(D(a, 2))}.$$
     Multiplying by $e^{-\varphi(a)}$ yields $|F(\zeta)| e^{-\varphi(a)} \le e^{96 M} \|f e^{-\varphi}\|_{L^p(D(a, 2))} = e^{96 M} B$.
   Thus in ALL cases $1 \le p \le \infty$,
   $$|F(\zeta)| \le e^{96 M + \varphi(a)} B \qquad \forall \zeta \in \overline{D(a, 1)}.$$
4. **Cauchy derivative bound on $D(a, 1/2)$:** For every $u \in D(a, 1/2)$, the closed disc $\overline{D(u, 1/2)}$ is contained in $\overline{D(a, 1)} \subset D(a, 2)$. By Cauchy's derivative inequality on the circle $|\zeta - u| = 1/2$ (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`),
   $$|F'(u)| \le \frac{e^{96 M + \varphi(a)} B}{1/2} = 2 e^{96 M + \varphi(a)} B \qquad \forall u \in D(a, 1/2).$$
5. **Mean Value Theorem on $D(a, 1/2)$:** For any $w \in D(a, 1/2)$, since $D(a, 1/2)$ is convex:
   $$|F(w) - F(a)| \le 2 e^{96 M + \varphi(a)} B\,|w - a|.$$
   Finally, $f(w) - f(a) e^{h(w)} = e^{h(w)}(F(w) - F(a))$, so multiplying by $e^{-\varphi(w)}$ and using $\mathrm{Re}\,h(w) - \varphi(w) \le 96 M - \varphi(a)$:
   $$|f(w) - f(a) e^{h(w)}| e^{-\varphi(w)} = |F(w) - F(a)| e^{\mathrm{Re}\,h(w) - \varphi(w)} \le 2 e^{192 M} B\,|w - a|. \quad\square$$

---

### 2.4 Lemma 1: Lipschitz/oscillation bound, gradient bound ($r \ge 1$), and counterexample ($0 < r < 1$) (N-04)

```lean
theorem lemma1_lipschitz (M r : ℝ) (hM : 0 < M) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f →
        ∀ z w : ℂ, dist z w ≤ 1 →
          |‖f z‖ ^ r * Real.exp (-r * φ z) - ‖f w‖ ^ r * Real.exp (-r * φ w)| ≤
            C * (fockNorm φ p f).toReal ^ r * dist z w

theorem lemma1_grad (M r : ℝ) (hM : 0 < M) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (m : ℝ), ContDiff ℝ 2 φ → 0 < m →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f →
        ∀ z : ℂ, f z ≠ 0 →
          ‖fderiv ℝ (fun w ↦ ‖f w‖ ^ r * Real.exp (-r * φ w)) z‖ ≤
            C * (fockNorm φ p f).toReal ^ r

theorem lemma1_grad_false_of_lt_one {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MemFock (fun z : ℂ ↦ ‖z‖ ^ 2) p id ∧
      ∀ C : ℝ, ∃ z : ℂ, z ≠ 0 ∧
        C < ‖fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ r * Real.exp (-r * ‖w‖ ^ 2)) z‖
```

**Proof of `lemma1_lipschitz` (in local form first, so the exact same estimate also proves `local_oscillation_sum`!).**
We first establish a **local $C^2$ oscillation bound** on $D(a, 1/2)$ (and similarly on $D(a, 1)$ by using $D(a, 3)$):

*Claim (Local $C^2$ Lipschitz estimate for $r = 1$):* There exists $C_1(M) > 0$ such that for every $\psi \in C^2(\mathbb{C})$ with $|\mathrm{paperLap}\,\psi| \le M$, every $1 \le p \le \infty$, every $a \in \mathbb{C}$, every $f$ holomorphic on $D(a, 3)$, and every $z, w \in \overline{D(a, 1)}$:
$$\big| |f(w)| e^{-\psi(w)} - |f(z)| e^{-\psi(z)} \big| \le C_1(M)\,N_p(f, \psi, D(a, 3))\,|w - z|,$$
where $N_p(f, \psi, D(a, 3))$ is the local weighted $L^p$ (or $L^\infty$) norm on $D(a, 3)$.

*Proof of Claim:* Apply `exists_local_holo_approx_deriv` to $\psi$ on $D(a, 2) \subset D(a, 3)$ to get $h$ holomorphic on $D(a, 2)$ with $h(a) = 0$,
$$|\psi(u) - \psi(a) - \mathrm{Re}\,h(u)| \le 192 M, \qquad \|\mathrm{fderiv}\,\mathbb{R}(\psi - \mathrm{Re}\,h)(u)\|_{\mathrm{op}} \le 48 M \qquad \forall u \in D(a, 2).$$
Set $F(u) := f(u) e^{-h(u)}$ (holomorphic on $D(a, 2)$) and $\alpha(u) := \psi(u) - \mathrm{Re}\,h(u)$ ($C^2$ on $D(a, 2)$ with $|\alpha(u) - \psi(a)| \le 192 M$ and $\|D\alpha(u)\| \le 48 M$). Then $|f(u)| e^{-\psi(u)} = |F(u)| e^{-\alpha(u)}$ on $D(a, 2)$. By the triangle inequality:
$$\big| |F(w)| e^{-\alpha(w)} - |F(z)| e^{-\alpha(z)} \big| \le |F(w) - F(z)|\,e^{-\alpha(w)} + |F(z)|\,|e^{-\alpha(w)} - e^{-\alpha(z)}|.$$
- **Bound on $F$ over $\overline{D(a, 3/2)}$:** For every $\zeta \in \overline{D(a, 3/2)}$, $D(\zeta, 1/2) \subset D(a, 2) \subset D(a, 3)$. By the unweighted mean-value + Hölder bound on $D(\zeta, 1/2)$ (radius $1/2$, area $\pi/4$, so $(\pi/4)^{-1/p} \le 4/\pi$ for all $1 \le p \le \infty$) and $|\alpha - \psi(a)| \le 192 M$:
  $$|F(\zeta)| \le \frac{4}{\pi}\,e^{192 M + \psi(a)}\,N_p(f, \psi, D(a, 3)) \qquad \forall \zeta \in \overline{D(a, 3/2)}.$$
- **First term:** For every $u \in \overline{D(a, 1)}$, $\overline{D(u, 1/2)} \subset \overline{D(a, 3/2)}$, so Cauchy's derivative bound on $|\zeta - u| = 1/2$ gives $|F'(u)| \le \frac{8}{\pi} e^{192 M + \psi(a)} N_p(f, \psi, D(a, 3))$. By MVT on the convex set $\overline{D(a, 1)}$ and $e^{-\alpha(w)} \le e^{192 M - \psi(a)}$,
  $$|F(w) - F(z)|\,e^{-\alpha(w)} \le \frac{8}{\pi}\,e^{384 M}\,N_p(f, \psi, D(a, 3))\,|w - z|.$$
- **Second term:** By MVT on $s \mapsto e^{-s}$ between $\alpha(z)$ and $\alpha(w)$ (both $\ge \psi(a) - 192 M$),
  $$|e^{-\alpha(w)} - e^{-\alpha(z)}| \le e^{192 M - \psi(a)} |\alpha(w) - \alpha(z)| \le 48 M e^{192 M - \psi(a)}\,|w - z|.$$
  Multiplying by $|F(z)| \le \frac{4}{\pi} e^{192 M + \psi(a)} N_p(f, \psi, D(a, 3))$ cancels $e^{\pm \psi(a)}$ and yields
  $$|F(z)|\,|e^{-\alpha(w)} - e^{-\alpha(z)}| \le \frac{192 M}{\pi}\,e^{384 M}\,N_p(f, \psi, D(a, 3))\,|w - z|.$$
Adding both terms proves the Claim with $C_1(M) := \frac{8 + 192 M}{\pi} e^{384 M}$—**without ever dividing by $|f|$ or worrying about zeros of $f$!**

Now deduce `lemma1_lipschitz` for any `IsBoundedLapWeight φ μ m M` and any $r \ge 1$:
1. **Lift from $r = 1$ to $r \ge 1$ (explaining NOTEBOOK N-04 item 1):** For any real $x, y \ge 0$ and $r \ge 1$, the Mean Value Theorem applied to $t \mapsto t^r$ (whose derivative $r t^{r - 1}$ is nondecreasing on $[0, \infty)$ **precisely because $r \ge 1$**) gives
   $$|x^r - y^r| \le r\,\max(x, y)^{r - 1}\,|x - y|.$$
2. **Apply to smooth mollifications $\psi_\delta$ ($\delta \to 0^+$):** For any $\delta > 0$, let $\psi_\delta$ be the smooth mollification of $\varphi$ from `exists_smooth_mollification` (M01), so $0 \le \psi_\delta - \varphi \le M\delta^2$ and $m \le \mathrm{paperLap}\,\psi_\delta \le M$. Given $z, w \in \mathbb{C}$ with $\mathrm{dist}(z, w) \le 1$, apply the Claim with $a = z$ (so $z, w \in \overline{D(z, 1)}$) and $N_p(f, \psi_\delta, D(z, 3)) \le \|f\|_{\psi_\delta, p}$, together with `lemma1_pointwise` giving $\max(|f(z)| e^{-\psi_\delta(z)}, |f(w)| e^{-\psi_\delta(w)}) \le C_0(M) \|f\|_{\psi_\delta, p}$:
   $$\big| |f(z)|^r e^{-r\psi_\delta(z)} - |f(w)|^r e^{-r\psi_\delta(w)} \big| \le r\,C_0(M)^{r-1}\,C_1(M)\,\|f\|_{\psi_\delta, p}^r\,|z - w|.$$
   By `fockNorm_le_of_abs_sub_le`, $\|f\|_{\psi_\delta, p} \le e^{M\delta^2} \|f\|_{\varphi, p}$.
3. **Pass to $\delta \to 0^+$:** Since $\psi_\delta(z) \to \varphi(z)$, $\psi_\delta(w) \to \varphi(w)$, and $e^{r M \delta^2} \to 1$, taking the limit as $\delta \to 0^+$ yields `lemma1_lipschitz` with $C(M, r) = r\,C_0(M)^{r-1}\,C_1(M)$. $\square$

**Proof of `lemma1_grad`.**
Let $\varphi \in C^2(\mathbb{C})$ satisfy $0 < m \le \mathrm{paperLap}\,\varphi \le M$. By `isBoundedLapWeight_of_contDiff`, $\varphi$ is an `IsBoundedLapWeight` with upper bound $M$. Let $C = C(M, r)$ be the constant from `lemma1_lipschitz`, and set $g(w) := \|f(w)\|^r e^{-r\varphi(w)}$.
- Because $f$ is entire and $f(z) \ne 0$, $w \mapsto \|f(w)\|^r = (\|f(w)\|^2)^{r/2}$ is Fréchet-differentiable at $z$, hence $g$ is Fréchet-differentiable at $z$ with derivative $L := \mathrm{fderiv}\,\mathbb{R}\,g\,z$.
- By `lemma1_lipschitz`, $|g(z + t v) - g(z)| \le C \|f\|_{\varphi, p}^r \cdot t \|v\|$ for all unit vectors $v \in \mathbb{C}$ and all $0 < t \le 1$.
- Dividing by $t$ and letting $t \to 0^+$ gives $|L(v)| = \lim_{t \to 0^+} \frac{|g(z + t v) - g(z)|}{t} \le C \|f\|_{\varphi, p}^r \|v\|$.
- Taking the operator norm yields $\|L\|_{\mathrm{op}} \le C \|f\|_{\varphi, p}^r$.

*(Remark on NOTEBOOK N-04 items 2–4:* Computing $\nabla g$ directly via Wirtinger derivatives at $f(z) \ne 0$ gives $|\nabla g| = 2|\partial_z g|$—fixing the paper's missing factor $2$—and writing $g = |f e^{-h}|^r e^{-r(\varphi - \mathrm{Re}\,h)}$ gives the paper's eq. (3.2) once the missing $e^{\varphi(z)}$ factor in the Cauchy estimate and the $w$-vs-$z$ typo are corrected. Deriving `lemma1_grad` directly from `lemma1_lipschitz` bypasses all of those manipulations while remaining completely uniform in $M, r$.) $\square$

**Proof of `lemma1_grad_false_of_lt_one` (N-04 item 1).**
Let $\varphi(w) = \|w\|^2$ and $f = \mathrm{id}$.
1. **`MemFock φ p id`:** Clearly `Differentiable ℂ id`.
   - For $p = \infty$: for every $w \in \mathbb{C}$, $\|w\| e^{-\|w\|^2} \le 1$ (since $e^t \ge 1 + t \ge t$ gives $t e^{-t^2} \le t / (1 + t^2) \le 1$). Thus $\mathrm{fockNorm}\,\varphi\,\infty\,\mathrm{id} \le 1 < \infty$.
   - For $1 \le p < \infty$: let $q = p.\mathrm{toReal} \ge 1$. By `BOC.lintegral_comp_normSq_sub`,
     $$\int_{\mathbb{C}} \|w\|^q e^{-q\|w\|^2}\,d\sigma(w) = \pi \int_0^\infty t^{q/2} e^{-q t}\,dt < \infty,$$
     since $t^{q/2} e^{-q t/2}$ is bounded on $[0, \infty)$ (e.g. $e^{q t/2} \ge \frac{(q t/2)^k}{k!}$ for $k = \lceil q/2 \rceil$) and $e^{-q t/2} \in L^1(0, \infty)$.
2. **Unbounded gradient as $z \to 0$:** Let $g(w) := \|w\|^r e^{-r\|w\|^2}$. For real $x > 0$ (viewed as $(x : \mathbb{C}) \ne 0$), $g$ is differentiable at $x$, and along the real direction $1 \in \mathbb{C}$:
   $$\mathrm{fderiv}\,\mathbb{R}\,g\,x\,(1) = \left.\frac{d}{dt}\right|_{t = x} \big(t^r e^{-r t^2}\big) = r x^{r - 1}(1 - 2 x^2) e^{-r x^2}.$$
   Hence $\| \mathrm{fderiv}\,\mathbb{R}\,g\,x \|_{\mathrm{op}} \ge | \mathrm{fderiv}\,\mathbb{R}\,g\,x\,(1) | = r x^{r - 1} |1 - 2 x^2| e^{-r x^2}$.
   Because $0 < r < 1$, we have $r - 1 < 0$, so as $x \to 0^+$: $x^{r - 1} \to +\infty$ while $(1 - 2 x^2) e^{-r x^2} \to 1$. Hence for every $C \in \mathbb{R}$, choosing $x \in (0, 1/2)$ sufficiently small yields $z = (x : \mathbb{C}) \ne 0$ with $C < \|\mathrm{fderiv}\,\mathbb{R}\,g\,z\|$. $\square$

---

### 2.5 Plancherel–Pólya inequalities (3.3)–(3.4) (p. 253, N-04 item 6)

```lean
theorem plancherel_polya_local (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (Γ : Set ℂ), (∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b) →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (⋃ γ ∈ Γ, ball γ 1) →
        seqNorm φ p Γ f ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
            (volume.restrict (⋃ γ ∈ Γ, ball γ 1))

theorem plancherel_polya {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsFiniteUnionSeparated Γ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f

theorem local_oscillation_sum {φ : ℂ → ℝ} {μ : Measure ℂ} {m M δ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ}
    (hδ : 0 < δ) (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ), 0 ≤ η → η ≤ 1 / 2 → ∀ (q : Γ → ℂ),
      (∀ γ : Γ, dist (q γ) γ ≤ η) → ∀ f : ℂ → ℂ, MemFock φ p f →
        ∑' γ : Γ, ENNReal.ofReal
          |‖f (q γ)‖ ^ p.toReal * Real.exp (-p.toReal * φ (q γ)) -
            ‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)| ≤
          ENNReal.ofReal (C * η) * fockNorm φ p f ^ p.toReal
```

**Proof of `plancherel_polya_local`.**
Set $r := \min(\delta / 2, 1) \in (0, 1]$, and let $C_0 > 0$ be the constant from `exists_local_pointwise_bound M r`. Let $U := \bigcup_{\gamma \in \Gamma} D(\gamma, 1)$ and $q := p.\mathrm{toReal} \ge 1$.
For each $\gamma \in \Gamma$, $D(\gamma, r) \subseteq D(\gamma, 1) \subseteq U$, so $f$ is holomorphic on $D(\gamma, r)$. Applying `exists_local_pointwise_bound` and raising to the $q$-th power gives
$$\mathrm{ofReal}\big(\|f(\gamma)\| e^{-\varphi(\gamma)}\big)^q \le \mathrm{ofReal}(C_0)^q \int^-_{D(\gamma, r)} \|f(w) e^{-\varphi(w)}\|_e^q\,d\sigma(w).$$
Because $r \le \delta / 2$, the balls $\{D(\gamma, r)\}_{\gamma \in \Gamma}$ are **pairwise disjoint** (`BOC.pairwiseDisjoint_ball_of_sep`), and $\Gamma$ is countable (`BOC.IsSeparated.countable`). Wrapping the integrand in `U.indicator` makes it globally measurable on $\mathbb{C}$ (since $U$ is open and $f$ is continuous on $U$), without changing its value on $D(\gamma, r) \subseteq U$ or on $U$. Summing over $\gamma \in \Gamma$ via countable additivity of `lintegral` on disjoint measurable sets (`lintegral_iUnion`) yields
$$\sum_{\gamma \in \Gamma} \mathrm{ofReal}\big(\|f(\gamma)\| e^{-\varphi(\gamma)}\big)^q \le \mathrm{ofReal}(C_0)^q \int^-_{\bigcup_{\gamma \in \Gamma} D(\gamma, r)} \|f(w) e^{-\varphi(w)}\|_e^q\,d\sigma(w) \le \mathrm{ofReal}(C_0)^q \int^-_U \|f(w) e^{-\varphi(w)}\|_e^q\,d\sigma(w).$$
Raising both sides to the $(1/q)$-th power yields `seqNorm φ p Γ f ≤ C * eLpNorm (f · e^{-φ}) p (volume.restrict U)` with $C = C_0.\mathrm{toNNReal}$. $\square$

**Proof of `plancherel_polya`.**
Write $\Gamma = \bigcup_{i : \mathrm{Fin}\,n} \Gamma_i$ with each $\Gamma_i$ separated. For each $i$, `plancherel_polya_local` (using `volume.restrict U ≤ volume`) gives $C_i \in \mathbb{R}_{\ge 0}$ with `seqNorm φ p (Γ_i) f ≤ C_i * fockNorm φ p f`. Raising to the $q$-th power ($q = p.\mathrm{toReal} \ge 1$) and summing over $i$:
$$\sum_{\gamma \in \Gamma} \mathrm{ofReal}(\|f(\gamma)\| e^{-\varphi(\gamma)})^q \le \sum_{i : \mathrm{Fin}\,n} \sum_{\gamma \in \Gamma_i} \mathrm{ofReal}(\|f(\gamma)\| e^{-\varphi(\gamma)})^q \le \left(\sum_{i : \mathrm{Fin}\,n} C_i^q\right) (\mathrm{fockNorm}\,\varphi\,p\,f)^q.$$
Taking $(1/q)$-th powers gives `seqNorm φ p Γ f ≤ C * fockNorm φ p f` with $C := \big(\sum_{i : \mathrm{Fin}\,n} C_i^q\big)^{1/q}$ (or simply $C := \sum_i C_i$). $\square$

**Proof of `local_oscillation_sum` (N-04 item 6).**
Let $q_0 := p.\mathrm{toReal} \ge 1$.
1. **Local $r = q_0$ oscillation estimate on $D(\gamma, 3)$:** For any $\tau > 0$, let $\psi_\tau$ be the smooth mollification of $\varphi$ (`exists_smooth_mollification`), so $0 \le \psi_\tau - \varphi \le M \tau^2$ and $m \le \mathrm{paperLap}\,\psi_\tau \le M$. Fix $\gamma \in \Gamma$ and $w = q(\gamma) \in \overline{D(\gamma, 1/2)}$.
   - For both $u = \gamma$ and $u = w$, $D(u, 1/2) \subset D(\gamma, 1) \subset D(\gamma, 3)$, so `exists_local_pointwise_bound M (1/2)` gives
     $$|f(u)| e^{-\psi_\tau(u)} \le C_{\mathrm{pt}}(M)\,\|f e^{-\psi_\tau}\|_{L^p(D(\gamma, 3))}.$$
   - By the local $C^2$ Lipschitz Claim in Section 2.4 (applied on $D(\gamma, 3)$ with $z = \gamma, w = q(\gamma) \in \overline{D(\gamma, 1/2)}$):
     $$\big| |f(q(\gamma))| e^{-\psi_\tau(q(\gamma))} - |f(\gamma)| e^{-\psi_\tau(\gamma)} \big| \le C_1(M)\,\|f e^{-\psi_\tau}\|_{L^p(D(\gamma, 3))}\,\eta.$$
   - Applying $|x^{q_0} - y^{q_0}| \le q_0 \max(x, y)^{q_0 - 1} |x - y|$ (valid since $q_0 \ge 1$!) gives
     $$\big| |f(q(\gamma))|^{q_0} e^{-q_0 \psi_\tau(q(\gamma))} - |f(\gamma)|^{q_0} e^{-q_0 \psi_\tau(\gamma)} \big| \le C_2(M, p)\,\eta \int_{D(\gamma, 3)} |f(\zeta)|^{q_0} e^{-q_0 \psi_\tau(\zeta)}\,d\sigma(\zeta),$$
     where $C_2(M, p) := q_0 C_{\mathrm{pt}}(M)^{q_0 - 1} C_1(M)$.
   - Using $e^{-q_0 \psi_\tau} \le e^{-q_0 \varphi}$ inside the integral and letting $\tau \to 0^+$ on the LHS gives the exact local bound for $\varphi$:
     $$\mathrm{ofReal}\big| |f(q(\gamma))|^{q_0} e^{-q_0 \varphi(q(\gamma))} - |f(\gamma)|^{q_0} e^{-q_0 \varphi(\gamma)} \big| \le \mathrm{ofReal}(C_2(M, p)\,\eta) \int^-_{D(\gamma, 3)} \|f(\zeta) e^{-\varphi(\zeta)}\|_e^{q_0}\,d\sigma(\zeta).$$
2. **Bounded-overlap summation over $\Gamma$:** Since $\Gamma$ is $\delta$-separated, `BOC.IsSeparated.exists_tsum_lintegral_ball_le` with radius $R = 3$ yields $N = \lfloor (6/\delta + 1)^2 \rfloor \in \mathbb{N}$ such that
   $$\sum_{\gamma \in \Gamma} \int^-_{D(\gamma, 3)} \|f(\zeta) e^{-\varphi(\zeta)}\|_e^{q_0}\,d\sigma(\zeta) \le N \int^-_{\mathbb{C}} \|f(\zeta) e^{-\varphi(\zeta)}\|_e^{q_0}\,d\sigma(\zeta) = N\,(\mathrm{fockNorm}\,\varphi\,p\,f)^{q_0}.$$
Setting $C := \max(1, N)\cdot C_2(M, p) > 0$ completes the proof. $\square$

---

### 2.6 Completeness and Montel normal families

```lean
theorem fock_tsum_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {fs : ℕ → ℂ → ℂ} (hfs : ∀ k, MemFock φ p (fs k))
    (hsum : (∑' k, fockNorm φ p (fs k)) < ∞) :
    MemFock φ p (fun z ↦ ∑' k, fs k z) ∧
      fockNorm φ p (fun z ↦ ∑' k, fs k z) ≤ ∑' k, fockNorm φ p (fs k) ∧
      TendstoLocallyUniformly (fun N z ↦ ∑ k ∈ Finset.range N, fs k z)
        (fun z ↦ ∑' k, fs k z) atTop

theorem exists_subseq_tendstoLocallyUniformly_fock {φs : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ}
    (hφs : TendstoLocallyUniformly φs ψ atTop) (hψ : Continuous ψ)
    {fs : ℕ → ℂ → ℂ} (hfs : ∀ j, Differentiable ℂ (fs j))
    {C : ℝ} (hC : ∀ j z, ‖fs j z‖ ≤ C * Real.exp (φs j z)) :
    ∃ (σ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono σ ∧ Differentiable ℂ f ∧
      TendstoLocallyUniformly (fun j ↦ fs (σ j)) f atTop ∧
      ∀ z, ‖f z‖ ≤ C * Real.exp (ψ z)
```

**Proof of `fock_tsum_memFock`.**
Let $S_N(z) := \sum_{k < N} f_k(z)$ and $S(z) := \sum'_{k} f_k(z)$.
1. **Locally uniform convergence (Weierstrass M-test):** Let $C_0 = C_0(M) > 0$ be the constant from `lemma1_pointwise`. For every compact $K \subseteq \mathbb{C}$, $B_K := \sup_{z \in K} e^{\varphi(z)} < \infty$ (since $\varphi$ is continuous). By `lemma1_pointwise`, for every $k \in \mathbb{N}$ and every $z \in K$:
   $$\|f_k(z)\| \le C_0 B_K\,(\mathrm{fockNorm}\,\varphi\,p\,f_k).\mathrm{toReal}.$$
   Since $\sum'_k \mathrm{fockNorm}\,\varphi\,p\,f_k < \infty$, the real series $\sum_k (\mathrm{fockNorm}\,\varphi\,p\,f_k).\mathrm{toReal}$ is summable (`ENNReal.summable_toReal`). Hence by the Weierstrass M-test, $\sum_k f_k(z)$ converges absolutely for every $z$, and $S_N \to S$ uniformly on every compact $K \subseteq \mathbb{C}$, i.e., `TendstoLocallyUniformly S_N S atTop`.
2. **Holomorphicity:** Each partial sum $S_N$ is entire (`Differentiable ℂ S_N`), and $S_N \to S$ locally uniformly on the open set $\mathbb{C}$. By Weierstrass's theorem (`TendstoLocallyUniformlyOn.differentiableOn` on `univ`), `Differentiable ℂ S`.
3. **Norm bound `fockNorm φ p S ≤ ∑' k, fockNorm φ p (fs k)`:**
   - If $p = \infty$: for every $z \in \mathbb{C}$, by `norm_tsum_le_tsum_norm`,
     $$\mathrm{ofReal}(\|S(z)\| e^{-\varphi(z)}) \le \sum'_k \mathrm{ofReal}(\|f_k(z)\| e^{-\varphi(z)}) \le \sum'_k \mathrm{fockNorm}\,\varphi\,\infty\,f_k.$$
     Taking `⨆ z` yields the bound.
   - If $1 \le p < \infty$: let $q := p.\mathrm{toReal} \ge 1$. For each $N \in \mathbb{N}$, Minkowski's triangle inequality (`eLpNorm_add_le`) by induction on $N$ gives
     $$\mathrm{fockNorm}\,\varphi\,p\,S_N \le \sum_{k < N} \mathrm{fockNorm}\,\varphi\,p\,f_k \le \sum'_k \mathrm{fockNorm}\,\varphi\,p\,f_k.$$
     Raising to the $q$-th power and applying Fatou's lemma (`lintegral_liminf_le`) to the pointwise convergent sequence $\|S_N(z) e^{-\varphi(z)}\|_e^q \to \|S(z) e^{-\varphi(z)}\|_e^q$ gives
     $$\int^- \|S(z) e^{-\varphi(z)}\|_e^q\,d\sigma(z) \le \liminf_{N \to \infty} \int^- \|S_N(z) e^{-\varphi(z)}\|_e^q\,d\sigma(z) \le \left(\sum'_k \mathrm{fockNorm}\,\varphi\,p\,f_k\right)^q.$$
     Taking $(1/q)$-th powers yields `fockNorm φ p S ≤ ∑' k, fockNorm φ p (fs k) < ∞`, so `MemFock φ p S`. $\square$

**Proof of `exists_subseq_tendstoLocallyUniformly_fock`.**
If $C < 0$, then `hC 0 0` yields $0 \le \|f_0(0)\| \le C e^{\varphi_0(0)} < 0$, impossible. Assume $C \ge 0$.
1. **Uniform bounds and equicontinuity on closed discs $\overline{D(0, n)}$ ($n \ge 1$):** Fix $n \in \mathbb{N}$. Because $\overline{D(0, n+1)}$ is compact, $\psi$ is continuous, and $\varphi_j \to \psi$ uniformly on $\overline{D(0, n+1)}$ (`TendstoUniformlyOn`), there exists $J_n \in \mathbb{N}$ such that $\varphi_j(z) \le \sup_{\overline{D(0, n+1)}} \psi + 1 =: B_n$ for all $j \ge J_n$ and all $z \in \overline{D(0, n+1)}$, whence $\|f_j(z)\| \le C e^{B_n}$ for all $j \ge J_n$ and $z \in \overline{D(0, n+1)}$. For the finitely many indices $j < J_n$, each $f_j$ is entire (hence continuous on the compact ball $\overline{D(0, n+1)}$), so $K_j := \sup_{z \in \overline{D(0, n+1)}} \|f_j(z)\| < \infty$. Setting $M_n := \max\bigl(C e^{B_n},\; \max_{j < J_n} K_j\bigr)$ (without needing boundedness of $\varphi_j$ for $j < J_n$!) yields
   $$\|f_j(z)\| \le M_n \qquad \forall j \in \mathbb{N},\; \forall z \in \overline{D(0, n+1)}.$$
   For every $w \in \overline{D(0, n)}$, $\overline{D(w, 1)} \subseteq \overline{D(0, n+1)}$, so Cauchy's derivative bound (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) yields $\|f_j'(w)\| \le M_n$. By the Mean Value Theorem on the convex disc $\overline{D(0, n)}$,
   $$\|f_j(z) - f_j(w)\| \le M_n\,|z - w| \qquad \forall j \in \mathbb{N},\; \forall z, w \in \overline{D(0, n)}.$$
2. **Arzelà–Ascoli + Cantor diagonalization:** For each $n \ge 1$, the sequence $\{f_j|_{\overline{D(0, n)}}\}$ is uniformly bounded and uniformly equicontinuous in the Banach space $C(\overline{D(0, n)}, \mathbb{C})$ of continuous functions on the compact metric space $\overline{D(0, n)}$. By the Arzelà–Ascoli theorem, every subsequence has a further subsequence converging uniformly on $\overline{D(0, n)}$. Inductively extract nested subsequences $\sigma_n$ converging uniformly on $\overline{D(0, n)}$ and set $\sigma(k) := \sigma_k(k)$. Then $\sigma$ is strictly increasing and $f_{\sigma(j)}$ converges uniformly on every $\overline{D(0, n)}$ (hence on every compact subset of $\mathbb{C}$) to a limit function $f : \mathbb{C} \to \mathbb{C}$.
3. **Entireness and pointwise bound:** By Weierstrass's theorem (`TendstoLocallyUniformlyOn.differentiableOn`), $f$ is entire. For each $z \in \mathbb{C}$, passing to the limit as $j \to \infty$ in $\|f_{\sigma(j)}(z)\| \le C e^{\varphi_{\sigma(j)}(z)}$ using $f_{\sigma(j)}(z) \to f(z)$ and $\varphi_{\sigma(j)}(z) \to \psi(z)$ gives $\|f(z)\| \le C e^{\psi(z)}$. $\square$
