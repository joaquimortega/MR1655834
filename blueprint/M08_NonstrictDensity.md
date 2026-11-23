# M08 — Nonstrict Density Conditions (Corollary 1, Proposition 4, Corollary 2)

**Lean file:** [`BeurlingDensity/NonstrictDensity.lean`](../BeurlingDensity/NonstrictDensity.lean)  
**Paper reference:** J. Ortega-Cerdà & K. Seip, *Beurling-type density theorems for weighted $L^p$ spaces of entire functions*, J. Analyse Math. **75** (1998), §5 (pp. 258–259).  
**Notebook items addressed:**
- **N-16** (Corollary 1 proof repaired: sampling case uses Theorem 2(a) of [1] on an interpolating test sequence with $D^+_\varphi(\Lambda) < 2/\pi$; interpolating case uses Theorem 2(b) of [1] on a sampling test sequence with $D^-_\varphi(\Lambda) > 2/\pi$);
- **N-17** (Proposition 4 repaired: explicit `IsFiniteUnionSeparated Γ` hypothesis, explicit $0 < \varepsilon < m$, pointwise bound $|g(z, \gamma)| \le C$ taken *before* integrating in $z$ to avoid measurability issues in Tonelli, and explicit use of `phiTrans_add_quadratic` to connect $W(\Gamma', \varphi - \frac{\varepsilon}{2}|z|^2)$ with $W(\Gamma', \varphi)$).

---

## 1. Dependencies

| Source | Exact Lean declaration(s) | Role in M08 |
|---|---|---|
| **M00 (`BeurlingDensity.Defs`)** | `BD.paperLap`, `BD.IsBoundedLapWeight`, `BD.fockNorm`, `BD.MemFock`, `BD.MemFockZero`, `BD.seqNorm`, `BD.IsSampling`, `BD.IsSamplingZero`, `BD.IsInterpolating`, `BD.IsUniquenessSet`, `BD.IsSeparated`, `BD.IsFiniteUnionSeparated`, `BD.densityQuot`, `BD.lowerDensity`, `BD.upperDensity`, `BD.criticalDensity`, `BD.phiTrans`, `BD.WeakLimitSet` | Statement-level definitions |
| **M01 (`BeurlingDensity.Regularization`)** | `BD.paperLap_eq_boc_lap`, `BD.exists_smooth_mollification`, `BD.exists_isBoundedLapWeight_sub_quadratic`, `BD.isSampling_iff_of_abs_sub_le`, `BD.isInterpolating_iff_of_abs_sub_le`, `BD.lowerDensity_le_upperDensity`, `BD.lowerDensity_le_mul_add_quadratic` | Smooth regularization $\psi$ with `BOC.GoodWeight (2ψ)` and unchanged densities; weight $\varphi - \varepsilon|z|^2$; density transfer under $+\varepsilon\cdot\mathrm{vol}$ |
| **M02 (`BeurlingDensity.LocalEstimates`)** *(transitively imported via M03/M04)* | `BD.lemma1_pointwise`, `BD.plancherel_polya` | Verifying $h_z \in \mathcal{F}^\infty_\varphi$ in Proposition 4 ($p = \infty$), and upper sampling bound for $\Gamma$ in $\mathcal{F}^2_{\varphi - \varepsilon|z|^2}$ |
| **M03 (`BeurlingDensity.BergmanAndDbar`)** | `BD.exists_l1_reproducing_of_isSamplingZero`, `BD.isSampling_top_iff_zero` | Hahn–Banach $\ell^1$ reproducing formula in Proposition 4 ($p = \infty$) |
| **M04 (`BeurlingDensity.BasicNecessary`)** | `BD.prop2` | Extracting a separated sampling subsequence $\Gamma' \subseteq \Gamma$ in Proposition 4 ($1 \le p < \infty$) |
| **M05 (`BeurlingDensity.Translations`)** | `BD.phiTrans_add_quadratic` | Exact shift $(\varphi - \frac{\varepsilon}{2}|z|^2)_\zeta + \frac{\varepsilon}{2}|z|^2 = \varphi_\zeta$ in Proposition 4 ($1 \le p < \infty$) |
| **M06 (`BeurlingDensity.CompactwiseLimits`)** | `BD.lemma3`, `BD.theorem3` | Sampling stability under compactwise limits and Beurling uniqueness characterization in Proposition 4 ($1 \le p < \infty$) |
| **M07 (`BeurlingDensity.Comparison`)** | `BD.lemma4` | Ramanathan–Steger density comparison in Corollary 1 |
| **`BOC` (`BerndtssonOrtegaCerda.Plane.Averaged`, `Defs`, `Geometry.Separated`, `Calculus.Polar`, `Calculus.Wirtinger`)** | `BOC.theorem2a`, `BOC.theorem2b`, `BOC.GoodWeight`, `BOC.IsThinAvg`, `BOC.IsDenseAvg`, `BOC.avgLap`, `BOC.lap_const_mul`, `BOC.fockNormSq`, `BOC.seqNormSq`, `BOC.MemFock`, `BOC.IsSampling`, `BOC.IsInterpolating`, `BOC.IsSeparated`, `BOC.IsSeparated.finite_inter_ball`, `BOC.IsSeparated.isClosed`, `BOC.IsSeparated.countable`, `BOC.lintegral_comp_norm_sub` | $p = 2$ sufficiency theorems of Berndtsson–Ortega-Cerdà [1], closedness/countability/finiteness of separated sets, Gaussian polar integral |
| **Mathlib** | `intermediate_value_Icc` / `StrictMono.surjective`, `MeasureTheory.lintegral_tsum`, `Real.exp_add`, `Complex.norm_exp`, `ENNReal.ofReal`, `Filter.liminf`, `Filter.limsup`, `Complex.volume_ball` | Strip mass inversion, Tonelli over countable $\Gamma$, Cauchy–Schwarz, density limit calculations |

---

## 2. Strip/Rectangle Construction of Test Sequences of Exact Density $1/c$

#### Theorem (`BD.exists_separated_with_density`)

```lean
/-- Strip/rectangle construction (p. 258): for every `c > 0`, there is a uniformly separated set
`Λ ⊆ ℂ` with `D^-_φ(Λ) = D^+_φ(Λ) = 1 / c`. -/
theorem exists_separated_with_density {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c) :
    ∃ Λ : Set ℂ, IsSeparated Λ ∧
      lowerDensity μ Λ = ENNReal.ofReal c⁻¹ ∧ upperDensity μ Λ = ENNReal.ofReal c⁻¹ := sorry
```

#### Detailed Proof

Identify $\mathbb{C} \cong \mathbb{R} \times \mathbb{R}$ via $x + i y \leftrightarrow (x, y)$ (preserving Lebesgue measure $\sigma$).

**Step 1: Vertical strips and cumulative $\mu$-mass functions.**  
Partition $\mathbb{C}$ into vertical strips $S_k := [k, k + 1) \times \mathbb{R}$ ($k \in \mathbb{Z}$). For each fixed $k \in \mathbb{Z}$, define $F_k : \mathbb{R} \to \mathbb{R}$ by
$$
F_k(y) := \begin{cases}
  \bigl(\mu([k, k + 1) \times [0, y))\bigr).\mathrm{toReal} & \text{if } y \ge 0, \\
  -\bigl(\mu([k, k + 1) \times [y, 0))\bigr).\mathrm{toReal} & \text{if } y < 0.
\end{cases}
$$
For any $y_1 \le y_2$ in $\mathbb{R}$, additivity of $\mu$ on disjoint measurable rectangles gives
$$
F_k(y_2) - F_k(y_1) = \bigl(\mu([k, k + 1) \times [y_1, y_2))\bigr).\mathrm{toReal}.
$$
Since $m\,\sigma \le \mu \le M\,\sigma$ and $\sigma([k, k + 1) \times [y_1, y_2)) = 1 \cdot (y_2 - y_1) = y_2 - y_1$, we have
$$
m(y_2 - y_1) \le F_k(y_2) - F_k(y_1) \le M(y_2 - y_1) \qquad \forall\,y_1 \le y_2.
$$
Because $0 < m \le M$, $F_k$ is strictly increasing, $M$-Lipschitz (hence continuous), satisfies $F_k(0) = 0$, and tends to $\pm\infty$ as $y \to \pm\infty$ (since $|F_k(y)| \ge m|y|$). By the intermediate value theorem, $F_k : \mathbb{R} \to \mathbb{R}$ is a strictly increasing bijection.

**Step 2: Partition into rectangles of exact $\mu$-mass $c$.**  
For every $(k, j) \in \mathbb{Z} \times \mathbb{Z}$, set $y_{k, j} := F_k^{-1}(j c)$ and define the half-open rectangle
$$
Q_{k, j} := [k, k + 1) \times [y_{k, j}, y_{k, j + 1}) \subseteq \mathbb{C}.
$$
Let $h_{k, j} := y_{k, j + 1} - y_{k, j}$ be the height of $Q_{k, j}$. Then:
1. *Exact partition:* The rectangles $\{Q_{k, j}\}_{k, j \in \mathbb{Z}}$ are pairwise disjoint and $\bigcup_{k, j \in \mathbb{Z}} Q_{k, j} = \mathbb{C}$ (since $y_{k, j} \to \pm\infty$ as $j \to \pm\infty$).
2. *Exact $\mu$-mass:* $\mu(Q_{k, j}) = \mathrm{ofReal}\bigl(F_k(y_{k, j + 1}) - F_k(y_{k, j})\bigr) = \mathrm{ofReal}(c)$.
3. *Uniform height bounds:* From $m h_{k, j} \le c \le M h_{k, j}$,
   $$
   \frac{c}{M} \le h_{k, j} \le \frac{c}{m} \qquad \forall\,k, j \in \mathbb{Z}.
   $$
4. *Uniform diameter bound:* Every $Q_{k, j}$ has width $1$ and height at most $c/m$, so for any $u, v \in Q_{k, j}$,
   $$
   |u - v| \le \sqrt{1^2 + (c/m)^2} \le 1 + \frac{c}{m} =: D_0.
   $$

**Step 3: Center points $\lambda_{k, j}$ and uniform $\min(1, c/M)$-separation.**  
Define the center of each rectangle $Q_{k, j}$:
$$
\lambda_{k, j} := \left(k + \frac{1}{2}\right) + i\,\frac{y_{k, j} + y_{k, j + 1}}{2} \in Q_{k, j},
\qquad
\Lambda := \{\lambda_{k, j} : k, j \in \mathbb{Z}\}.
$$
Take any $(k, j) \ne (k', j')$:
- If $k \ne k'$: $|\operatorname{Re}\lambda_{k, j} - \operatorname{Re}\lambda_{k', j'}| = |k - k'| \ge 1$, so $|\lambda_{k, j} - \lambda_{k', j'}| \ge 1$.
- If $k = k'$ and $j \ne j'$: assume without loss of generality $j < j'$, so $j + 1 \le j'$ and $y_{k, j + 1} \le y_{k, j'}$. Then
  $$
  \operatorname{Im}\lambda_{k, j'} - \operatorname{Im}\lambda_{k, j}
  = \frac{h_{k, j'}}{2} + (y_{k, j'} - y_{k, j + 1}) + \frac{h_{k, j}}{2}
  \ge \frac{c}{2M} + 0 + \frac{c}{2M} = \frac{c}{M}.
  $$

Therefore $(k, j) \mapsto \lambda_{k, j}$ is injective and $\Lambda$ is uniformly separated with separation constant $\delta := \min(1, c/M) > 0$.

**Step 4: Exact uniform density $D^-_\varphi(\Lambda) = D^+_\varphi(\Lambda) = 1/c$.**  
Fix any $z \in \mathbb{C}$ and any radius $R > D_0$. Let $J(z, R) := \{(k, j) \in \mathbb{Z}^2 : \lambda_{k, j} \in B(z, R)\}$; by injectivity of $(k, j) \mapsto \lambda_{k, j}$, $(\Lambda \cap B(z, R)).\mathrm{encard} = \# J(z, R)$.

- *Upper bound ($D^+_\varphi(\Lambda) \le 1/c$):*  
  For every $(k, j) \in J(z, R)$ and every $w \in Q_{k, j}$, we have $|w - z| \le |w - \lambda_{k, j}| + |\lambda_{k, j} - z| < D_0 + R$, so $Q_{k, j} \subseteq B(z, R + D_0)$. By pairwise disjointness of $\{Q_{k, j}\}$ and $\mu(Q_{k, j}) = \mathrm{ofReal}(c)$:
  $$
  \mathrm{ofReal}(c)\cdot(\Lambda \cap B(z, R)).\mathrm{encard}
  = \sum_{(k, j) \in J(z, R)} \mu(Q_{k, j})
  \le \mu(B(z, R + D_0)).
  $$
  Dividing by $\mathrm{ofReal}(c)\,\mu(B(z, R))$ and using the uniform concentric-disc estimate from M07 Step 6:
  $$
  \mathrm{densityQuot}\,\mu\,\Lambda\,R\,z
  \le \mathrm{ofReal}(c^{-1})\,\frac{\mu(B(z, R + D_0))}{\mu(B(z, R))}
  \le \mathrm{ofReal}(c^{-1})\,\mathrm{ofReal}\!\left(1 + \frac{M}{m}\left(\frac{2 D_0}{R} + \frac{D_0^2}{R^2}\right)\right).
  $$
  Taking $\sup_{z \in \mathbb{C}}$ and $\limsup_{R \to \infty}$ yields $\mathrm{upperDensity}\,\mu\,\Lambda \le \mathrm{ofReal}(c^{-1})$.

- *Lower bound ($D^-_\varphi(\Lambda) \ge 1/c$):*  
  Take any $w \in B(z, R - D_0)$. Because $\{Q_{k, j}\}$ partitions $\mathbb{C}$, $w \in Q_{k, j}$ for a unique $(k, j)$, and then $|\lambda_{k, j} - z| \le |\lambda_{k, j} - w| + |w - z| < D_0 + (R - D_0) = R$, so $(k, j) \in J(z, R)$. Thus $B(z, R - D_0) \subseteq \bigcup_{(k, j) \in J(z, R)} Q_{k, j}$. Taking $\mu$-measure:
  $$
  \mu(B(z, R - D_0)) \le \sum_{(k, j) \in J(z, R)} \mu(Q_{k, j}) = \mathrm{ofReal}(c)\cdot(\Lambda \cap B(z, R)).\mathrm{encard}.
  $$
  Moreover, $\mu(B(z, R) \setminus B(z, R - D_0)) \le M\pi\bigl(R^2 - (R - D_0)^2\bigr) \le 2 M\pi R D_0$, while $\mu(B(z, R)) \ge m\pi R^2$, so for $R > \max(D_0, 2 M D_0 / m)$:
  $$
  \frac{\mu(B(z, R - D_0))}{\mu(B(z, R))} = 1 - \frac{\mu(B(z, R) \setminus B(z, R - D_0))}{\mu(B(z, R))}
  \ge 1 - \frac{2 M D_0}{m R} > 0.
  $$
  Hence
  $$
  \mathrm{ofReal}(c^{-1})\,\mathrm{ofReal}\!\left(1 - \frac{2 M D_0}{m R}\right) \le \mathrm{densityQuot}\,\mu\,\Lambda\,R\,z.
  $$
  Taking $\inf_{z \in \mathbb{C}}$ and $\liminf_{R \to \infty}$ yields $\mathrm{ofReal}(c^{-1}) \le \mathrm{lowerDensity}\,\mu\,\Lambda$.

Combining both bounds with `BD.lowerDensity_le_upperDensity μ Λ` gives
$$
\mathrm{ofReal}(c^{-1}) \le \mathrm{lowerDensity}\,\mu\,\Lambda \le \mathrm{upperDensity}\,\mu\,\Lambda \le \mathrm{ofReal}(c^{-1}),
$$
so both densities equal $\mathrm{ofReal}(c^{-1})$. $\blacksquare$

---

## 3. Bridge to `BOC.theorem2a` and `BOC.theorem2b` via Smooth Mollification

### 3.1. Exact Translation Between `BD` ($p = 2$, weight $\psi$) and `BOC` (weight $2\psi$)

In `BeurlingDensity/Defs.lean`, $\mathcal{F}^2_\psi$ is weighted by $e^{-\psi}$ inside $L^2$ (squared norm $\int |f|^2 e^{-2\psi}\,d\sigma$), whereas in `BerndtssonOrtegaCerda/Defs.lean`, `BOC.MemFock Φ` uses squared norm $\int |f|^2 e^{-\Phi}\,d\sigma$ with no factor of $2$. Setting $\Phi := 2\psi$ produces exact identities:

1. **Norms and spaces:** For every continuous $\psi : \mathbb{C} \to \mathbb{R}$, every `AEStronglyMeasurable f volume` (in particular every `Differentiable ℂ f`), every $a : \mathbb{C} \to \mathbb{C}$, and every $\Gamma \subseteq \mathbb{C}$,
   $$
   \bigl(\mathrm{BD.fockNorm}\,\psi\,2\,f\bigr)^2 = \mathrm{BOC.fockNormSq}\,(2\psi)\,f,
   \qquad
   \bigl(\mathrm{BD.seqNorm}\,\psi\,2\,\Gamma\,a\bigr)^2 = \mathrm{BOC.seqNormSq}\,(2\psi)\,\Gamma\,a.
   $$
   *(Proof: Continuity of $\psi$ and `AEStronglyMeasurable f volume` imply `AEStronglyMeasurable (fun z ↦ f z * exp (-ψ z)) volume` — essential under Mathlib `v4.36.0` where `eLpNorm` returns `∞` for non-`AEStronglyMeasurable` functions — so `(eLpNorm (fun z ↦ f z * exp (-ψ z)) 2 volume)^2 = ∫⁻ z, ‖f z * exp (-ψ z)‖ₑ^2 = ∫⁻ z, ofReal (‖f z‖^2 * exp (-2 * ψ z))`; for `seqNorm`, no measurability hypothesis is needed.)*  
   Consequently (since `MemFock` requires `Differentiable ℂ f`, hence continuous, hence `AEStronglyMeasurable`):
   - `BD.MemFock ψ 2 f ↔ BOC.MemFock (2ψ) f`;
   - `BD.IsInterpolating ψ 2 Γ ↔ BOC.IsInterpolating (2ψ) Γ`;
   - `BD.IsSampling ψ 2 Γ ↔ BOC.IsSampling (2ψ) Γ` (if $A \cdot \mathrm{BOC.fockNormSq} \le \mathrm{BOC.seqNormSq} \le B \cdot \mathrm{BOC.fockNormSq}$ with $A > 0$, then taking $C := \max(A^{-1/2}, B^{1/2}, 1) > 0$ gives `C⁻¹ * BD.seqNorm ≤ BD.fockNorm ≤ C * BD.seqNorm`, and conversely $A = C^{-2} > 0$, $B = C^2$);
   - `BD.IsSeparated Γ ↔ BOC.IsSeparated Γ` (definitionally identical).

2. **Laplacian and averaged density:** For $\psi \in C^\infty(\mathbb{C})$ with $m \le \mathrm{paperLap}\,\psi \le M$ and measure $\mu_\psi := \mathrm{volume.withDensity}(\mathrm{ofReal} \circ \mathrm{paperLap}\,\psi)$:
   - By `BD.paperLap_eq_boc_lap` and `BOC.lap_const_mul`, $\mathrm{BOC.lap}\,(2\psi) = 2\,\mathrm{paperLap}\,\psi \ge 2m > 0$.
   - Hence for every $z \in \mathbb{C}$ and $r > 0$,
     $$
     \mathrm{BOC.avgLap}\,(2\psi)\,z\,r
     = \frac{1}{\pi r^2}\int_{B(z, r)} 2\,\mathrm{paperLap}\,\psi(\zeta)\,d\sigma(\zeta)
     = \frac{2}{\pi r^2}\,\bigl(\mu_\psi(B(z, r))\bigr).\mathrm{toReal} \ge 2m.
     $$
   - Therefore $\bigl(\mu_\psi(B(z, r))\bigr).\mathrm{toReal} = \frac{\pi r^2}{2}\,\mathrm{BOC.avgLap}\,(2\psi)\,z\,r \in (0, \infty)$, and for any finite set $\Gamma \cap B(z, r)$:
     $$
     \frac{\#(\Gamma \cap B(z, r))}{(\mu_\psi(B(z, r))).\mathrm{toReal}}
     = \frac{2}{\pi}\cdot\frac{\#(\Gamma \cap B(z, r)) / r^2}{\mathrm{BOC.avgLap}\,(2\psi)\,z\,r}.
     \tag{$\ddagger$}
     $$

### 3.2. $p = 2$ Interpolation and Sampling Sufficiency

#### Theorems (`BD.isInterpolating_two_of_upperDensity_lt`, `BD.isSampling_two_of_lowerDensity_gt`)

```lean
/-- Sufficiency of `D^+_φ(Γ) < 2/π` for interpolation in `𝓕^2_φ` (via `BOC.theorem2a` = [1,
Theorem 2a] on the smooth mollification `2ψ`). -/
theorem isInterpolating_two_of_upperDensity_lt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hd : upperDensity μ Γ < criticalDensity) :
    IsInterpolating φ 2 Γ := sorry

/-- Sufficiency of `D^-_φ(Γ) > 2/π` for sampling in `𝓕^2_φ` (via `BOC.theorem2b` = [1,
Theorem 2b] on the smooth mollification `2ψ`). -/
theorem isSampling_two_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hd : criticalDensity < lowerDensity μ Γ) :
    IsSampling φ 2 Γ := sorry
```

#### Detailed Proof of `isInterpolating_two_of_upperDensity_lt`

1. Apply `BD.exists_smooth_mollification hφ one_pos` (with $\delta = 1$) to obtain $\psi \in C^\infty(\mathbb{C})$ with $m \le \mathrm{paperLap}\,\psi \le M$, $0 \le \psi - \varphi \le M$ (so $|\psi - \varphi| \le M$), `BOC.GoodWeight (2ψ)`, and $\mathrm{upperDensity}\,\mu_\psi\,\Gamma = \mathrm{upperDensity}\,\mu\,\Gamma < \mathrm{ofReal}(2/\pi)$.
2. By `ENNReal.exists_between`, choose $\eta \in (0, 2/\pi)$ such that $\mathrm{upperDensity}\,\mu_\psi\,\Gamma < \mathrm{ofReal}(2/\pi - \eta)$ (works cleanly even when `upperDensity = 0`). By the definition of `limsup`, there exists $r > 0$ such that
   $$
   \sup_{z \in \mathbb{C}} \mathrm{densityQuot}\,\mu_\psi\,\Gamma\,r\,z < \mathrm{ofReal}\!\left(\frac{2}{\pi} - \eta\right).
   $$
3. For every $z \in \mathbb{C}$, $\Gamma \cap B(z, r)$ is finite (`BOC.IsSeparated.finite_inter_ball`), and by $(\ddagger)$:
   $$
   \frac{\#(\Gamma \cap B(z, r))}{r^2}
   < \frac{\pi}{2}\left(\frac{2}{\pi} - \eta\right)\mathrm{BOC.avgLap}\,(2\psi)\,z\,r
   = \mathrm{BOC.avgLap}\,(2\psi)\,z\,r - \frac{\pi\eta}{2}\,\mathrm{BOC.avgLap}\,(2\psi)\,z\,r
   \le \mathrm{BOC.avgLap}\,(2\psi)\,z\,r - \pi m \eta,
   $$
   where we used $\mathrm{BOC.avgLap}\,(2\psi)\,z\,r \ge 2m$. Setting $\delta := \pi m \eta > 0$, we obtain `BOC.IsThinAvg (2ψ) Γ`.
4. By `BOC.theorem2a (2ψ) hGood Γ hsep hThin`, we get `BOC.IsInterpolating (2ψ) Γ`, hence `BD.IsInterpolating ψ 2 Γ` (§3.1), and by `BD.isInterpolating_iff_of_abs_sub_le` (since $|\psi - \varphi| \le M$), `BD.IsInterpolating φ 2 Γ`. $\blacksquare$

#### Detailed Proof of `isSampling_two_of_lowerDensity_gt`

1. Obtain the same smooth mollification $\psi$ from `BD.exists_smooth_mollification hφ one_pos`, so `BOC.GoodWeight (2ψ)` and $\mathrm{ofReal}(2/\pi) < \mathrm{lowerDensity}\,\mu_\psi\,\Gamma$.
2. By `ENNReal.exists_between`, choose a finite real $\eta > 0$ such that $\mathrm{ofReal}(2/\pi + \eta) < \mathrm{lowerDensity}\,\mu_\psi\,\Gamma$ (works cleanly even when `lowerDensity = ∞`). By the definition of `liminf`, there exists $r > 0$ such that for every $z \in \mathbb{C}$,
   $$
   \mathrm{ofReal}\!\left(\frac{2}{\pi} + \eta\right) < \mathrm{densityQuot}\,\mu_\psi\,\Gamma\,r\,z.
   $$
3. Since $\Gamma \cap B(z, r)$ is finite (`BOC.IsSeparated.finite_inter_ball`), converting to reals via $(\ddagger)$ gives for every $z \in \mathbb{C}$:
   $$
   \frac{\#(\Gamma \cap B(z, r))}{r^2}
   > \frac{\pi}{2}\left(\frac{2}{\pi} + \eta\right)\mathrm{BOC.avgLap}\,(2\psi)\,z\,r
   = \mathrm{BOC.avgLap}\,(2\psi)\,z\,r + \frac{\pi\eta}{2}\,\mathrm{BOC.avgLap}\,(2\psi)\,z\,r
   \ge \mathrm{BOC.avgLap}\,(2\psi)\,z\,r + \pi m \eta.
   $$
   Setting $\delta := \pi m \eta > 0$ gives `BOC.IsDenseAvg (2ψ) Γ`.
4. By `BOC.theorem2b (2ψ) hGood Γ hsep hDense`, we get `BOC.IsSampling (2ψ) Γ`, hence `BD.IsSampling ψ 2 Γ`, and by `BD.isSampling_iff_of_abs_sub_le`, `BD.IsSampling φ 2 Γ`. $\blacksquare$

---

## 4. Repaired Corollary 1 — Nonstrict Density Bounds for $\mathcal{F}^2_\varphi$ (NOTEBOOK N-16)

#### Theorems (`BD.corollary1_sampling`, `BD.corollary1_interp`)

```lean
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
```

#### Detailed Proof (Repairing All Three Swaps of NOTEBOOK N-16)

- **Proof of `corollary1_sampling`:**  
  Let $\varepsilon > 0$ be arbitrary, and put $c := \frac{\pi}{2} + \varepsilon > \frac{\pi}{2} > 0$.
  1. By `exists_separated_with_density hφ hc`, there exists a uniformly separated set $\Lambda \subseteq \mathbb{C}$ with
     $$
     D^-_\varphi(\Lambda) = D^+_\varphi(\Lambda) = \mathrm{ofReal}\!\left(\frac{1}{\pi/2 + \varepsilon}\right) < \mathrm{ofReal}\!\left(\frac{2}{\pi}\right) = \mathrm{criticalDensity}.
     $$
  2. Because $D^+_\varphi(\Lambda) < 2/\pi$ (note: **upper** density and **Theorem 2(a)** of [1], correcting the printed paper's $D^-$ and Theorem 2(b)), `isInterpolating_two_of_upperDensity_lt` yields `IsInterpolating φ 2 Λ`.
  3. Applying **Lemma 4** (`BD.lemma4 hφ hI_Λ hsep hS`) to the interpolating sequence $\Lambda$ and the separated sampling sequence $\Gamma$ yields
     $$
     \mathrm{ofReal}\!\left(\frac{1}{\pi/2 + \varepsilon}\right) = \mathrm{lowerDensity}\,\mu\,\Lambda \le \mathrm{lowerDensity}\,\mu\,\Gamma.
     $$
  4. Letting $\varepsilon \downarrow 0$, $\mathrm{ofReal}((\pi/2 + \varepsilon)^{-1}) \to \mathrm{ofReal}(2/\pi) = \mathrm{criticalDensity}$, so $\mathrm{criticalDensity} \le \mathrm{lowerDensity}\,\mu\,\Gamma$.

- **Proof of `corollary1_interp`:**  
  Let $\varepsilon \in (0, \pi/2)$ be arbitrary, and put $c := \frac{\pi}{2} - \varepsilon \in (0, \pi/2)$.
  1. By `exists_separated_with_density hφ hc`, there exists a uniformly separated set $\Lambda \subseteq \mathbb{C}$ with
     $$
     D^-_\varphi(\Lambda) = D^+_\varphi(\Lambda) = \mathrm{ofReal}\!\left(\frac{1}{\pi/2 - \varepsilon}\right) > \mathrm{ofReal}\!\left(\frac{2}{\pi}\right) = \mathrm{criticalDensity}.
     $$
  2. Because $D^-_\varphi(\Lambda) > 2/\pi$ (using **Theorem 2(b)** of [1] to construct a **sampling** sequence $\Lambda$, correcting the printed paper's backwards citation of Theorem 2(a) and interpolation), `isSampling_two_of_lowerDensity_gt` yields `IsSampling φ 2 Λ`.
  3. Applying **Lemma 4** (`BD.lemma4 hφ hI hsep_Λ hS_Λ`) to the interpolating sequence $\Gamma$ and the separated sampling sequence $\Lambda$ yields
     $$
     \mathrm{upperDensity}\,\mu\,\Gamma \le \mathrm{upperDensity}\,\mu\,\Lambda = \mathrm{ofReal}\!\left(\frac{1}{\pi/2 - \varepsilon}\right).
     $$
  4. Letting $\varepsilon \downarrow 0$, $\mathrm{ofReal}((\pi/2 - \varepsilon)^{-1}) \to \mathrm{ofReal}(2/\pi) = \mathrm{criticalDensity}$, so $\mathrm{upperDensity}\,\mu\,\Gamma \le \mathrm{criticalDensity}$. $\blacksquare$

---

## 5. Repaired Proposition 4 — $\mathcal{F}^p_\varphi$-Sampling Implies $\mathcal{F}^2_{\varphi - \varepsilon|z|^2}$-Sampling (NOTEBOOK N-17)

#### Theorem (`BD.prop4`)

```lean
/-- **Proposition 4 (pp. 258–259, NOTEBOOK N-17):** If `Γ` is a finite union of uniformly separated
sequences and is sampling for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then for every `0 < ε < m`, `Γ` is sampling
for `𝓕^2_{φ - ε|z|²}`. -/
theorem prop4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ) (hS : IsSampling φ p Γ)
    {ε : ℝ} (hε0 : 0 < ε) (hεm : ε < m) :
    IsSampling (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 Γ := sorry
```

#### Detailed Proof

Set $\varphi_\varepsilon(z) := \varphi(z) - \varepsilon|z|^2$. By `BD.exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm`, there exists a measure $\nu_\varepsilon$ such that `IsBoundedLapWeight φ_ε ν_ε (m - ε) (M - ε)` and $\mu = \nu_\varepsilon + \mathrm{ofReal}(\varepsilon)\cdot\sigma$. Note that since `hfin : IsFiniteUnionSeparated Γ`:
- $\Gamma$ is countable (finite union of separated, hence countable, sets via `BOC.IsSeparated.countable`);
- by `BD.plancherel_polya` applied to $(\varphi_\varepsilon, \nu_\varepsilon)$ and $p = 2$, there exists $C_{\mathrm{PP}} > 0$ such that
  $$
  \mathrm{seqNorm}\,\varphi_\varepsilon\,2\,\Gamma\,f \le C_{\mathrm{PP}}\,\mathrm{fockNorm}\,\varphi_\varepsilon\,2\,f
  \qquad \forall\,f \in \mathcal{F}^2_{\varphi_\varepsilon}.
  $$

Thus, in both cases below, it suffices to prove the lower sampling bound $\mathrm{fockNorm}\,\varphi_\varepsilon\,2\,f \le K\,\mathrm{seqNorm}\,\varphi_\varepsilon\,2\,\Gamma\,f$ for all $f \in \mathcal{F}^2_{\varphi_\varepsilon}$.

---

### Case 1: $p = \infty$ (Gaussian Factor + Hahn–Banach $\ell^1$ Formula + Continuous Tonelli)

1. **Hahn–Banach $\ell^1$ reproducing family:**  
   By `BD.isSampling_top_iff_zero hφ Γ`, `hS : IsSampling φ ∞ Γ` gives `IsSamplingZero φ Γ`, say with constant $C > 0$. Since `hfin : IsFiniteUnionSeparated Γ` writes $\Gamma$ as a finite union of separated sets and each separated set intersects `ball 0 R` finitely (`BOC.IsSeparated.finite_inter_ball`), we have `hfin' : ∀ R : ℝ, (Γ ∩ ball 0 R).Finite`. By `BD.exists_l1_reproducing_of_isSamplingZero hφ hfin'`, for every $z \in \mathbb{C}$ there exists $g_z : \Gamma \to \mathbb{C}$ such that
   $$
   \sum_{\gamma \in \Gamma} |g_z(\gamma)| \le C
   $$
   (in particular $|g_z(\gamma)| \le C$ for every $\gamma \in \Gamma$) and for every $h \in \mathcal{F}^\infty_\varphi$,
   $$
   h(z) e^{-\varphi(z)} = \sum_{\gamma \in \Gamma} g_z(\gamma)\,h(\gamma) e^{-\varphi(\gamma)}.
   $$

2. **Gaussian test function $h_z \in \mathcal{F}^\infty_\varphi$:**  
   Fix any $f \in \mathcal{F}^2_{\varphi_\varepsilon}$ and any $z \in \mathbb{C}$. Define the entire function
   $$
   h_z(w) := f(w)\,\exp\!\bigl(2\varepsilon \bar{z} w - \varepsilon|z|^2\bigr).
   $$
   Using the exact algebraic identity $2\operatorname{Re}(\bar{z} w) - |z|^2 = |w|^2 - |w - z|^2$, we obtain for every $w \in \mathbb{C}$:
   $$
   \begin{aligned}
   |h_z(w)| e^{-\varphi(w)}
   &= |f(w)|\,\exp\!\bigl(\varepsilon|w|^2 - \varepsilon|w - z|^2 - \varphi(w)\bigr) \\
   &= |f(w)| e^{-\varphi_\varepsilon(w)} e^{-\varepsilon|w - z|^2}.
   \end{aligned}
   $$
   By `BD.lemma1_pointwise` applied to $(\varphi_\varepsilon, \nu_\varepsilon)$ and $f \in \mathcal{F}^2_{\varphi_\varepsilon}$, we have $|f(w)| e^{-\varphi_\varepsilon(w)} \le C_1 \|f\|_{\varphi_\varepsilon, 2} < \infty$ uniformly in $w \in \mathbb{C}$. Therefore $|h_z(w)| e^{-\varphi(w)} \le C_1 \|f\|_{\varphi_\varepsilon, 2}$, so $h_z \in \mathcal{F}^\infty_\varphi$.

3. **Pointwise bound eliminating $g_z$ before integration (NOTEBOOK N-17, item 3):**  
   Evaluating at $w = z$ gives $|h_z(z)| e^{-\varphi(z)} = |f(z)| e^{-\varphi_\varepsilon(z)}$. Applying the reproducing formula to $h_z$ and taking moduli:
   $$
   |f(z)| e^{-\varphi_\varepsilon(z)}
   \le \sum_{\gamma \in \Gamma} |g_z(\gamma)|\,|f(\gamma)| e^{-\varphi_\varepsilon(\gamma)} e^{-\varepsilon|\gamma - z|^2}.
   $$
   Apply Cauchy–Schwarz to the sum by splitting $|g_z(\gamma)| = |g_z(\gamma)|^{1/2} \cdot |g_z(\gamma)|^{1/2}$:
   $$
   |f(z)|^2 e^{-2\varphi_\varepsilon(z)}
   \le \left(\sum_{\gamma \in \Gamma} |g_z(\gamma)|\right)
       \left(\sum_{\gamma \in \Gamma} |g_z(\gamma)|\,|f(\gamma)|^2 e^{-2\varphi_\varepsilon(\gamma)} e^{-2\varepsilon|\gamma - z|^2}\right).
   $$
   Now bound $\sum_{\gamma \in \Gamma} |g_z(\gamma)| \le C$ **and** bound $|g_z(\gamma)| \le C$ pointwise for every $\gamma \in \Gamma$ **before** integrating in $z$:
   $$
   |f(z)|^2 e^{-2\varphi_\varepsilon(z)}
   \le C^2 \sum_{\gamma \in \Gamma} |f(\gamma)|^2 e^{-2\varphi_\varepsilon(\gamma)} e^{-2\varepsilon|\gamma - z|^2}
   \qquad \forall\,z \in \mathbb{C}.
   $$
   Crucially, the potentially non-measurable choice function $z \mapsto g_z(\gamma)$ has been eliminated completely: each summand $z \mapsto |f(\gamma)|^2 e^{-2\varphi_\varepsilon(\gamma)} e^{-2\varepsilon|\gamma - z|^2}$ is nonnegative, continuous, and measurable.

4. **Tonelli's theorem and exact Gaussian integral:**  
   Because $\Gamma$ is countable, integrating over $z \in \mathbb{C}$ in $\mathbb{R}_{\ge 0}^\infty$ and interchanging $\int^-$ and $\sum'$ (`MeasureTheory.lintegral_tsum`) yields
   $$
   \int_{\mathbb{C}}^- \mathrm{ofReal}\bigl(|f(z)|^2 e^{-2\varphi_\varepsilon(z)}\bigr)\,d\sigma(z)
   \le C^2 \sum_{\gamma \in \Gamma} \mathrm{ofReal}\bigl(|f(\gamma)|^2 e^{-2\varphi_\varepsilon(\gamma)}\bigr)
     \int_{\mathbb{C}}^- \mathrm{ofReal}\bigl(e^{-2\varepsilon|z - \gamma|^2}\bigr)\,d\sigma(z).
   $$
   By polar coordinates (`BOC.lintegral_comp_norm_sub`), for every $\gamma \in \mathbb{C}$:
   $$
   \int_{\mathbb{C}} e^{-2\varepsilon|z - \gamma|^2}\,d\sigma(z)
   = 2\pi \int_0^\infty r e^{-2\varepsilon r^2}\,dr
   = 2\pi\left[-\frac{1}{4\varepsilon}e^{-2\varepsilon r^2}\right]_0^\infty
   = \frac{\pi}{2\varepsilon}.
   $$
   Taking square roots gives
   $$
   \mathrm{fockNorm}\,\varphi_\varepsilon\,2\,f
   \le C\sqrt{\frac{\pi}{2\varepsilon}}\,\mathrm{seqNorm}\,\varphi_\varepsilon\,2\,\Gamma\,f
   \qquad \forall\,f \in \mathcal{F}^2_{\varphi_\varepsilon}.
   $$
   Combined with the Plancherel–Pólya upper bound, this proves `IsSampling φ_ε 2 Γ` in Case 1.

---

### Case 2: $1 \le p < \infty$ (Reduction to $p = \infty$ via Lemma 3, `phiTrans_add_quadratic`, and Theorem 3)

1. **Passing to a separated (hence closed) sampling subsequence $\Gamma' \subseteq \Gamma$:**  
   By **Proposition 2** (`BD.prop2 hφ hp hS`), there exists $\Gamma' \subseteq \Gamma$ with `hsep' : IsSeparated Γ'` and `hS' : IsSampling φ p Γ'`. By `BOC.IsSeparated.isClosed`, $\Gamma'$ is closed.

2. **Half-step weight $\varphi_{\varepsilon/2}$:**  
   Define $\varphi_{\varepsilon/2}(z) := \varphi(z) - \frac{\varepsilon}{2}|z|^2$. Since $0 < \varepsilon/2 < m$, `BD.exists_isBoundedLapWeight_sub_quadratic` yields a measure $\nu_{\varepsilon/2}$ such that
   $$
   \mathrm{IsBoundedLapWeight}\,\varphi_{\varepsilon/2}\,\nu_{\varepsilon/2}\,\Bigl(m - \frac{\varepsilon}{2}\Bigr)\,\Bigl(M - \frac{\varepsilon}{2}\Bigr)
   \qquad \text{and} \qquad
   \mu = \nu_{\varepsilon/2} + \mathrm{ofReal}\!\left(\frac{\varepsilon}{2}\right)\cdot\sigma.
   $$

3. **Claim: $\Gamma'$ is sampling for $\mathcal{F}^\infty_{\varphi_{\varepsilon/2}}$.**  
   We prove this via **Theorem 3** (`BD.theorem3`) applied to $(\varphi_{\varepsilon/2}, \nu_{\varepsilon/2})$ and the closed set $\Gamma'$. Let $(\Lambda, \psi) \in W(\Gamma', \varphi_{\varepsilon/2}) = \mathrm{WeakLimitSet}\,\nu_{\varepsilon/2}\,\Gamma'$; we must prove `IsUniquenessSet ψ ∞ Λ`.
   - By definition of `WeakLimitSet`, $\Lambda$ is closed and there exists $a : \mathbb{N} \to \mathbb{C}$ such that $(\Gamma' - a_j) \rightharpoonup \Lambda$ and $\mathrm{phiTrans}\,\nu_{\varepsilon/2}\,(a_j) \to \psi$ locally uniformly.
   - Apply **M05's quadratic normalization identity** (`BD.phiTrans_add_quadratic` to $(\varphi_{\varepsilon/2}, \nu_{\varepsilon/2})$ with $c = \varepsilon/2 \ge 0$): since $\mu = \nu_{\varepsilon/2} + \mathrm{ofReal}(\varepsilon/2)\cdot\sigma$, for every $j \in \mathbb{N}$ and $z \in \mathbb{C}$:
     $$
     \mathrm{phiTrans}\,\mu\,(a_j)\,z = \mathrm{phiTrans}\,\nu_{\varepsilon/2}\,(a_j)\,z + \frac{\varepsilon}{2}|z|^2.
     $$
   - Defining $\tilde{\psi}(z) := \psi(z) + \frac{\varepsilon}{2}|z|^2$, it follows immediately that $\mathrm{phiTrans}\,\mu\,(a_j) \to \tilde{\psi}$ locally uniformly on $\mathbb{C}$ (adding the fixed function $\frac{\varepsilon}{2}|z|^2$ preserves locally uniform convergence). Hence $(\Lambda, \tilde{\psi}) \in \mathrm{WeakLimitSet}\,\mu\,\Gamma' = W(\Gamma', \varphi)$.
   - By **Lemma 3** (`BD.lemma3 hφ hp hsep' hS'`), $\Lambda$ is a sampling sequence for $\mathcal{F}^p_{\tilde{\psi}}$, and in particular a uniqueness set for $\mathcal{F}^p_{\tilde{\psi}}$.
   - Now let $f \in \mathcal{F}^\infty_\psi$ vanish on $\Lambda$. Note that $\tilde{\psi}$ is continuous (since $\psi$ is a locally uniform limit of continuous functions $\varphi_{a_j}$), so $z \mapsto f(z) e^{-\tilde{\psi}(z)}$ is continuous (hence `AEStronglyMeasurable`, ensuring `eLpNorm` coincides with `eLpNorm'`). Let $p_0 := p.\mathrm{toReal} \in [1, \infty)$ and $B := (\mathrm{fockNorm}\,\psi\,\infty\,f).\mathrm{toReal} < \infty$. For every $z \in \mathbb{C}$,
     $$
     |f(z)| e^{-\tilde{\psi}(z)} = |f(z)| e^{-\psi(z)}\,e^{-(\varepsilon/2)|z|^2} \le B\,e^{-(\varepsilon/2)|z|^2},
     $$
     and integrating the $p_0$-th power in polar coordinates gives
     $$
     \int_{\mathbb{C}} |f(z)|^{p_0} e^{-p_0 \tilde{\psi}(z)}\,d\sigma(z)
     \le B^{p_0}\int_{\mathbb{C}} e^{-(p_0 \varepsilon / 2)|z|^2}\,d\sigma(z)
     = B^{p_0}\,\frac{2\pi}{p_0 \varepsilon} < \infty.
     $$
     Hence $f \in \mathcal{F}^p_{\tilde{\psi}}$. Because $f|_\Lambda = 0$ and $\Lambda$ is a uniqueness set for $\mathcal{F}^p_{\tilde{\psi}}$, we conclude $f = 0$.

   Thus `IsUniquenessSet ψ ∞ Λ` holds for every $(\Lambda, \psi) \in W(\Gamma', \varphi_{\varepsilon/2})$, and **Theorem 3** implies `IsSampling φ_{ε/2} ∞ Γ'`.

4. **Applying Case 1 at the second half-step $\varepsilon/2$ and lifting from $\Gamma'$ to $\Gamma$:**  
   Observe that $0 < \frac{\varepsilon}{2} < m - \frac{\varepsilon}{2}$ (precisely equivalent to $\varepsilon < m$), $\Gamma'$ is uniformly separated (hence `IsFiniteUnionSeparated Γ'`), and $\varphi_{\varepsilon/2}(z) - \frac{\varepsilon}{2}|z|^2 = \varphi(z) - \varepsilon|z|^2 = \varphi_\varepsilon(z)$. Applying Case 1 ($p = \infty$) to the weight $\varphi_{\varepsilon/2}$, the set $\Gamma'$, and step $\varepsilon/2$ yields `IsSampling φ_ε 2 Γ'`, giving $K' > 0$ such that for all $f \in \mathcal{F}^2_{\varphi_\varepsilon}$,
   $$
   \mathrm{fockNorm}\,\varphi_\varepsilon\,2\,f
   \le K'\,\mathrm{seqNorm}\,\varphi_\varepsilon\,2\,\Gamma'\,f
   \le K'\,\mathrm{seqNorm}\,\varphi_\varepsilon\,2\,\Gamma\,f
   $$
   (using $\Gamma' \subseteq \Gamma$). Combining this lower bound with the Plancherel–Pólya upper bound for $\Gamma$ (using `hfin`) with $C := \max(K', C_{\mathrm{PP}}) > 0$ yields `IsSampling φ_ε 2 Γ`. $\blacksquare$

---

## 6. Corollary 2 — Nonstrict Lower Density Bound for All $1 \le p \le \infty$

#### Theorem (`BD.corollary2`)

```lean
/-- **Corollary 2 (p. 259):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`), then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ) :
    criticalDensity ≤ lowerDensity μ Γ := sorry
```

#### Detailed Proof

Take any $\varepsilon \in (0, m)$.
1. Since `hsep : IsSeparated Γ`, $\Gamma$ is trivially a finite union of uniformly separated sequences (`n = 1`, `Γs 0 = Γ`).
2. By **Proposition 4** (`BD.prop4 hφ hp hfin hS hε0 hεm`), $\Gamma$ is sampling for $\mathcal{F}^2_{\varphi_\varepsilon}$, where $\varphi_\varepsilon(z) := \varphi(z) - \varepsilon|z|^2$.
3. By `BD.exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm`, there exists $\nu_\varepsilon$ such that `IsBoundedLapWeight φ_ε ν_ε (m - ε) (M - ε)` and $\mu = \nu_\varepsilon + \mathrm{ofReal}(\varepsilon)\cdot\sigma$.
4. By **Corollary 1** (`BD.corollary1_sampling` applied to $(\varphi_\varepsilon, \nu_\varepsilon)$ and $\Gamma$),
   $$
   \mathrm{criticalDensity} \le \mathrm{lowerDensity}\,\nu_\varepsilon\,\Gamma.
   $$
5. Apply `BD.lowerDensity_le_mul_add_quadratic` to the weight $(\varphi_\varepsilon, \nu_\varepsilon)$ with lower Laplacian bound $m - \varepsilon > 0$ and quadratic increment $\varepsilon \ge 0$: since $\nu_\varepsilon + \mathrm{ofReal}(\varepsilon)\cdot\sigma = \mu$,
   $$
   \mathrm{lowerDensity}\,\nu_\varepsilon\,\Gamma
   \le \mathrm{ofReal}\!\left(1 + \frac{\varepsilon}{m - \varepsilon}\right)\,\mathrm{lowerDensity}\,\mu\,\Gamma
   = \mathrm{ofReal}\!\left(\frac{m}{m - \varepsilon}\right)\,\mathrm{lowerDensity}\,\mu\,\Gamma.
   $$
6. Combining (4) and (5) and multiplying by $\mathrm{ofReal}((m - \varepsilon)/m) = \mathrm{ofReal}(1 - \varepsilon/m)$:
   $$
   \mathrm{ofReal}\!\left(1 - \frac{\varepsilon}{m}\right)\,\mathrm{criticalDensity} \le \mathrm{lowerDensity}\,\mu\,\Gamma
   \qquad \forall\,\varepsilon \in (0, m).
   $$
7. Letting $\varepsilon \downarrow 0$, $\mathrm{ofReal}(1 - \varepsilon/m) \to 1$, whence $\mathrm{criticalDensity} \le \mathrm{lowerDensity}\,\mu\,\Gamma$. $\blacksquare$
