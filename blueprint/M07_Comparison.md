# M07 — Ramanathan–Steger Comparison Lemma (Lemma 4)

**Lean file:** [`BeurlingDensity/Comparison.lean`](../BeurlingDensity/Comparison.lean)  
**Paper reference:** J. Ortega-Cerdà & K. Seip, *Beurling-type density theorems for weighted $L^p$ spaces of entire functions*, J. Analyse Math. **75** (1998), §5 (pp. 256–258), Lemma 4.  
**Notebook items addressed:**
- **N-13** (explicit use of `bergmanKernel_diag_lower` for $\|k(\cdot, i)\|_2 \simeq 1$, and direct construction of the biorthogonal family $k^*_i = (R_I|_{H_I})^{-1}(e^{\varphi(i)}\delta_i)$ without abstract Riesz-basis machinery);
- **N-14** (self-adjoint positive contraction $0 \le T = P_I P_S \le I$ on $W_I$ giving $\operatorname{tr}(T) \le \operatorname{rank}(T) \le \dim W_S$, and restoration of $P_I$ in $\langle P_S k_i - k_i, P_I k^*_i\rangle$);
- **N-15** (explicit multiplicative constant in the Theorem B tail bound and separation of the target tolerance $\varepsilon$ from the Theorem B decay exponent $\varepsilon_B$).

---

## 1. Dependencies

| Source | Exact Lean declaration(s) | Role in M07 |
|---|---|---|
| **M00 (`BeurlingDensity.Defs`)** | `BD.IsBoundedLapWeight`, `BD.fockNorm`, `BD.MemFock`, `BD.seqNorm`, `BD.IsSampling`, `BD.IsInterpolating`, `BD.interpConst`, `BD.IsSeparated`, `BD.densityQuot`, `BD.lowerDensity`, `BD.upperDensity`, `BD.IsBergmanKernel` | Hilbert space $\mathcal{F}^2_\varphi$, sampling/interpolation, Bergman kernel, uniform densities $D^\pm_\varphi$ |
| **M02 (`BeurlingDensity.LocalEstimates`)** | `BD.lemma1_pointwise`, `BD.plancherel_polya`, `BD.fock_tsum_memFock` | Completeness of $\mathcal{F}^2_\varphi$, boundedness of the restriction operator $R_I : \mathcal{F}^2_\varphi \to \ell^2_\varphi(I)$ |
| **M03 (`BeurlingDensity.BergmanAndDbar`)** | `BD.theoremB`, `BD.bergmanKernel_diag_lower` | Existence and off-diagonal exponential decay $|K(z, \zeta)| \le C_B e^{\varphi(z)+\varphi(\zeta)-\varepsilon_B|z-\zeta|}$; uniform diagonal lower bound $K(z,z) \ge c_{\mathrm{diag}} e^{2\varphi(z)}$ |
| **M04 (`BeurlingDensity.BasicNecessary`)** | `BD.prop3`, `BD.interpConst_lt_top` | Uniform separation of the interpolating set $I$; finiteness of $M_I = \mathrm{interpConst}\,\varphi\,2\,I < \infty$ |
| **`BOC` (`BerndtssonOrtegaCerda.*`)** | `BOC.IsSeparated.finite_inter_ball`, `BOC.ncard_inter_ball_le_of_sep'`, `BOC.IsSeparated.countable` | Finiteness of $I \cap B(z, R)$ and $S \cap B(z, R + \rho)$; uniform counting bound in the exponential tail sum |
| **Mathlib** | `InnerProductSpace`, `CompleteSpace`, `Submodule.orthogonalProjection`, `ContinuousLinearMap.adjoint`, `LinearMap.IsSymmetric.eigenvectorBasis`, `LinearMap.trace`, `LinearMap.rank`, `MeasureTheory.Lp`, `lp` ($\ell^2$), `Filter.liminf`, `Filter.limsup`, `Complex.volume_ball` | Hilbert space $\mathcal{F}^2_\varphi$, frame operator $F = \Theta^*\Theta$, Neumann inverse, orthogonal projections $P_I, P_S$, finite-dimensional spectral theorem and trace, passing from disc counts to `limsup`/`liminf` |

---

## 2. Statement of Lemma 4

```lean
/-- **Lemma 4 (Ramanathan–Steger comparison lemma, pp. 256–258):** If `I` is an interpolating
sequence for `𝓕^2_φ` and `S` is a uniformly separated sampling sequence for `𝓕^2_φ`, then
`D^+_φ(I) ≤ D^+_φ(S)` and `D^-_φ(I) ≤ D^-_φ(S)`. -/
theorem lemma4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {I S : Set ℂ}
    (hI : IsInterpolating φ 2 I) (hsep : IsSeparated S) (hS : IsSampling φ 2 S) :
    upperDensity μ I ≤ upperDensity μ S ∧ lowerDensity μ I ≤ lowerDensity μ S := sorry
```

---

## 3. Detailed Mathematical Proof

Throughout the proof we write the inner product on $\mathcal{F}^2_\varphi$ in the standard mathematical / paper convention (linear in the first slot, conjugate-linear in the second):
$$
\langle f, g\rangle := \int_{\mathbb{C}} f(z)\,\overline{g(z)}\,e^{-2\varphi(z)}\,d\sigma(z), \qquad
\|f\|_2 := \langle f, f\rangle^{1/2} = (\mathrm{fockNorm}\,\varphi\,2\,f).\mathrm{toReal}.
$$
*(Implementation note: Mathlib's `InnerProductSpace ℂ` uses the opposite convention `⟪f, g⟫_ℂ = ∫ conj (f z) * g z * exp (-2 * φ z)`, so every formula below carries over verbatim with the two arguments of `⟪·, ·⟫_ℂ` swapped.)*

---

### Step 1: Hilbert Space $\mathcal{F}^2_\varphi$ and Weighted Reproducing Kernels $k_w$

1. **Completeness of $\mathcal{F}^2_\varphi$:**  
   Identifying $f \in \mathcal{F}^2_\varphi$ with $f e^{-\varphi} \in L^2(\mathbb{C}, \sigma)$ embeds $\mathcal{F}^2_\varphi$ isometrically into $L^2(\mathbb{C}, \sigma)$. By `BD.fock_tsum_memFock` (or by `BD.lemma1_pointwise` + Montel/completeness of $L^2$), $\mathcal{F}^2_\varphi$ is a closed subspace of $L^2(\mathbb{C}, \sigma)$, hence a complex Hilbert space.

2. **Bergman kernel and weighted kernels $k_w$:**  
   By **Theorem B** (`BD.theoremB m M hφ.hm hφ.hmM`), there exist constants $C_B, \varepsilon_B > 0$ (depending only on $m, M$) and a Bergman kernel $K : \mathbb{C} \to \mathbb{C} \to \mathbb{C}$ satisfying `IsBergmanKernel φ K` and
   $$
   |K(z, \zeta)| \le C_B\,e^{\varphi(z) + \varphi(\zeta) - \varepsilon_B |z - \zeta|} \qquad \forall\,z, \zeta \in \mathbb{C}.
   $$
   By `BD.bergmanKernel_diag_lower m M hφ.hm hφ.hmM`, there exists $c_{\mathrm{diag}} > 0$ such that for all $w \in \mathbb{C}$, $K(w, w) \in \mathbb{R}$ and $K(w, w) \ge c_{\mathrm{diag}}\,e^{2\varphi(w)}$.

   For each $w \in \mathbb{C}$, define the weighted reproducing kernel
   $$
   k_w(z) := e^{-\varphi(w)}\,K(z, w).
   $$
   It satisfies four key properties:
   - *Membership:* $k_w \in \mathcal{F}^2_\varphi$ (since $z \mapsto K(z, w) \in \mathcal{F}^2_\varphi$).
   - *Reproducing identity:* For every $f \in \mathcal{F}^2_\varphi$, using Hermitian symmetry $\overline{K(z, w)} = K(w, z)$,
     $$
     \langle f, k_w\rangle = e^{-\varphi(w)}\int_{\mathbb{C}} f(z)\,K(w, z)\,e^{-2\varphi(z)}\,d\sigma(z) = e^{-\varphi(w)}\,f(w).
     $$
   - *Uniform norm bounds (NOTEBOOK N-13):* Taking $f = k_w$ gives
     $$
     \|k_w\|_2^2 = \langle k_w, k_w\rangle = e^{-\varphi(w)} k_w(w) = e^{-2\varphi(w)} K(w, w) \in [c_{\mathrm{diag}},\, C_B],
     $$
     so $\sqrt{c_{\mathrm{diag}}} \le \|k_w\|_2 \le \sqrt{C_B}$ uniformly in $w \in \mathbb{C}$.
   - *Off-diagonal exponential decay:* For all $i, s \in \mathbb{C}$,
     $$
     \bigl|e^{-\varphi(s)} k_i(s)\bigr| = \bigl|\langle k_i, k_s\rangle\bigr| = e^{-\varphi(s) - \varphi(i)} |K(s, i)| \le C_B\,e^{-\varepsilon_B |s - i|}.
     $$

---

### Step 2: Frame Operator $F$ and Dual Frame $\{\tilde{k}_s\}_{s \in S}$

Because $S$ is sampling for $\mathcal{F}^2_\varphi$ (`hS`), there exists $C_S > 0$ such that for all $f \in \mathcal{F}^2_\varphi$, setting $A := C_S^{-2} > 0$ and $B := C_S^2 > 0$,
$$
A\,\|f\|_2^2 \le \sum_{s \in S} |f(s)|^2 e^{-2\varphi(s)} = \sum_{s \in S} |\langle f, k_s\rangle|^2 \le B\,\|f\|_2^2.
$$
Evaluating at the nonzero function $k_0 \in \mathcal{F}^2_\varphi$ (which has $\|k_0\|_2^2 \ge c_{\mathrm{diag}} > 0$ by Step 1) yields $A \|k_0\|_2^2 \le B \|k_0\|_2^2$, hence $A \le B$ (and $C_S \ge 1$). (Note that $S$ is countable by `BOC.IsSeparated.countable`.)

1. **Analysis operator $\Theta$ and frame operator $F$:**  
   Define the bounded linear **analysis operator** $\Theta : \mathcal{F}^2_\varphi \to \ell^2(S)$ by
   $$
   (\Theta f)(s) := \langle f, k_s\rangle = e^{-\varphi(s)} f(s) \qquad (s \in S).
   $$
   Then $\sqrt{A}\,\|f\|_2 \le \|\Theta f\|_{\ell^2(S)} \le \sqrt{B}\,\|f\|_2$. Let $\Theta^* : \ell^2(S) \to \mathcal{F}^2_\varphi$ be its Hilbert-space adjoint, which satisfies $\|\Theta^*\| = \|\Theta\| \le \sqrt{B}$ and, for every $c \in \ell^2(S)$ and $g \in \mathcal{F}^2_\varphi$,
   $$
   \langle \Theta^* c, g\rangle = \langle c, \Theta g\rangle_{\ell^2(S)} = \sum_{s \in S} c_s \langle k_s, g\rangle.
   $$
   In fact the series $\sum_{s \in S} c_s k_s$ converges unconditionally in $\mathcal{F}^2_\varphi$ to $\Theta^* c$: testing the inner product identity directly against $g := \Theta^* c - \sum_{s \in E} c_s k_s$ for any finite subset $E \subseteq S$ yields
   $$
   \|g\|_2^2 = \langle g, g\rangle = \sum_{s \in S \setminus E} c_s \langle k_s, g\rangle
   \le \left(\sum_{s \in S \setminus E} |c_s|^2\right)^{1/2} \|\Theta g\|_{\ell^2(S)}
   \le \sqrt{B}\left(\sum_{s \in S \setminus E} |c_s|^2\right)^{1/2} \|g\|_2,
   $$
   hence $\bigl\|\Theta^* c - \sum_{s \in E} c_s k_s\bigr\|_2 \le \sqrt{B}\bigl(\sum_{s \in S \setminus E} |c_s|^2\bigr)^{1/2} \to 0$, giving `HasSum (fun s : S ↦ (c s) • k_s) (Θ* c)`.
   Define the **frame operator** $F := \Theta^* \Theta : \mathcal{F}^2_\varphi \to \mathcal{F}^2_\varphi$. Then:
   - $F$ is bounded and self-adjoint ($F^* = F$), with unconditional series representation $F f = \sum_{s \in S} \langle f, k_s\rangle k_s$;
   - $A I \le F \le B I$ in the quadratic-form sense:
     $$
     A\,\|f\|_2^2 \le \langle F f, f\rangle = \|\Theta f\|_{\ell^2(S)}^2 \le B\,\|f\|_2^2 \qquad \forall\,f \in \mathcal{F}^2_\varphi.
     $$

2. **Bounded invertibility of $F$ via Neumann series:**  
   Consider the self-adjoint operator $J := I - B^{-1} F$ on $\mathcal{F}^2_\varphi$ and set $c := 1 - A/B \in [0, 1)$. For every $f \in \mathcal{F}^2_\varphi$,
   $$
   0 \le \langle J f, f\rangle = \|f\|_2^2 - B^{-1}\langle F f, f\rangle \le c\,\|f\|_2^2.
   $$
   In particular $(u, v) \mapsto \langle J u, v\rangle$ is a positive semidefinite Hermitian form, so Cauchy–Schwarz at $u = f$, $v = J f$ gives
   $$
   \|J f\|_2^4 = \langle J f, J f\rangle^2 \le \langle J f, f\rangle\,\langle J(J f), J f\rangle \le (c\|f\|_2^2)(c\|J f\|_2^2) = c^2 \|f\|_2^2 \|J f\|_2^2,
   $$
   whence $\|J f\|_2 \le c\|f\|_2$ for all $f$ (and therefore $\|J\| \le 1 - A/B < 1$ without citing any external numerical-radius theorem).
   Hence the Neumann series $\sum_{n=0}^\infty J^n$ converges in operator norm to $(I - J)^{-1} = B F^{-1}$, so $F$ has a bounded self-adjoint inverse $F^{-1} = B^{-1}\sum_{n=0}^\infty J^n$ with operator norm bound
   $$
   \|F^{-1}\| \le B^{-1} \sum_{n=0}^\infty \left(1 - \frac{A}{B}\right)^n = \frac{1}{A}.
   $$

3. **Dual frame $\{\tilde{k}_s\}_{s \in S}$:**  
   Define for each $s \in S$:
   $$
   \tilde{k}_s := F^{-1} k_s \in \mathcal{F}^2_\varphi.
   $$
   It enjoys two crucial properties:
   - *Uniform norm bound:* For every $s \in S$,
     $$
     \|\tilde{k}_s\|_2 \le \|F^{-1}\|\,\|k_s\|_2 \le \frac{\sqrt{C_B}}{A}.
     $$
   - *Unconditional reconstruction formula:* For every $f \in \mathcal{F}^2_\varphi$, applying the continuous linear map $F^{-1}$ to the unconditionally convergent series $F f = \sum_{s \in S} e^{-\varphi(s)} f(s)\,k_s$ yields
     $$
     f = F^{-1}(F f) = \sum_{s \in S} e^{-\varphi(s)} f(s)\,\tilde{k}_s \qquad (\text{unconditionally in }\mathcal{F}^2_\varphi).
     $$

---

### Step 3: Biorthogonal Family $\{k^*_i\}_{i \in I}$ for the Interpolating Sequence $I$

1. By **Proposition 3** (`BD.prop3 hφ (by norm_num) hI`), $I$ is uniformly separated (`IsSeparated I`), hence countable (`BOC.IsSeparated.countable`) and `IsFiniteUnionSeparated I`.
2. By **Plancherel–Pólya** (`BD.plancherel_polya hφ`), the weighted restriction map
   $$
   R_I : \mathcal{F}^2_\varphi \longrightarrow \ell^2(I), \qquad (R_I f)(i) := e^{-\varphi(i)} f(i) = \langle f, k_i\rangle,
   $$
   is a bounded linear operator. (Equivalently, the unweighted restriction $R_I^{\mathrm{unw}} : \mathcal{F}^2_\varphi \to \ell^2_\varphi(I)$ is bounded, and $\ell^2_\varphi(I) \cong \ell^2(I)$ isometrically via $a_i \mapsto e^{-\varphi(i)} a_i$.)
3. By `BD.interpConst_lt_top hφ (by norm_num) hI`, the interpolation constant $M_I := (\mathrm{interpConst}\,\varphi\,2\,I).\mathrm{toReal}$ is finite.
4. Let $H_I := (\ker R_I)^\perp \subseteq \mathcal{F}^2_\varphi$, which is a closed Hilbert subspace of $\mathcal{F}^2_\varphi$. Consider the restriction $R_I|_{H_I} : H_I \to \ell^2(I)$:
   - *Injective:* $\ker(R_I|_{H_I}) = H_I \cap \ker R_I = (\ker R_I)^\perp \cap \ker R_I = \{0\}$.
   - *Surjective with inverse norm $\le M_I$:* For any $c \in \ell^2(I)$ and any $M' > M_I$, by definition of `interpConst` (as an infimum) applied to the unweighted datum $a_i := e^{\varphi(i)} c_i$ (which has $\mathrm{seqNorm}\,\varphi\,2\,I\,a = \|c\|_{\ell^2(I)} < \infty$), there exists $f \in \mathcal{F}^2_\varphi$ with $R_I f = c$ and $\|f\|_2 \le M' \|c\|_{\ell^2(I)}$. Let $f_0 := P_{H_I} f$ be the orthogonal projection of $f$ onto $H_I$. Since $f - f_0 \in H_I^\perp = \ker R_I$, we have $R_I f_0 = R_I f = c$ and $\|f_0\|_2 \le \|f\|_2 \le M' \|c\|_{\ell^2(I)}$. Note that $f_0$ is independent of $M'$ (by injectivity of $R_I|_{H_I}$). Letting $M' \downarrow M_I$ gives
     $$
     \|(R_I|_{H_I})^{-1} c\|_2 \le M_I \|c\|_{\ell^2(I)} \qquad \forall\,c \in \ell^2(I).
     $$
5. **Definition of $k^*_i$ (NOTEBOOK N-13):** For each $i \in I$, let $\delta_i \in \ell^2(I)$ be the unit coordinate vector ($\delta_i(j) = 1$ if $j = i$, $0$ otherwise), and set
   $$
   k^*_i := (R_I|_{H_I})^{-1}(\delta_i) \in H_I
   \qquad \bigl(\text{equivalently } (R_I^{\mathrm{unw}}|_{H_I})^{-1}(e^{\varphi(i)}\delta_i)\bigr).
   $$
   Then for all $i, j \in I$:
   - *Biorthogonality:* $\langle k^*_i, k_j\rangle = (R_I k^*_i)(j) = \delta_i(j) = \delta_{ij}$, hence $\langle k_j, k^*_i\rangle = \overline{\langle k^*_i, k_j\rangle} = \delta_{ij}$;
   - *Uniform norm bound:* $\|k^*_i\|_2 \le M_I \|\delta_i\|_{\ell^2(I)} = M_I$.

---

### Step 4: Finite-Dimensional Subspaces $W_I, W_S$ and the Trace Comparison on $T = P_I P_S$

Fix a center $z \in \mathbb{C}$, a radius $R > 0$, and a buffer $\rho > 0$ (to be chosen in Step 5 depending only on $\varepsilon, m, M, I, S$, completely independent of $z$ and $R$). Set
$$
I_R := I \cap B(z, R), \qquad S_{R+\rho} := S \cap B(z, R + \rho).
$$
Both $I_R$ and $S_{R+\rho}$ are finite sets (`BOC.IsSeparated.finite_inter_ball`). Define two finite-dimensional subspaces of $\mathcal{F}^2_\varphi$:
$$
W_I := \operatorname{span}_{\mathbb{C}}\{k_i : i \in I_R\}, \qquad
W_S := \operatorname{span}_{\mathbb{C}}\{\tilde{k}_s : s \in S_{R+\rho}\}.
$$
*(Crucial detail: $W_S$ is spanned by the **dual** frame elements $\tilde{k}_s$, NOT by $k_s$, so that the truncated reconstruction $\sum_{s \in S_{R+\rho}} e^{-\varphi(s)} k_i(s)\,\tilde{k}_s$ lies directly in $W_S$ in Step 5.)*

Let $P_I : \mathcal{F}^2_\varphi \to \mathcal{F}^2_\varphi$ and $P_S : \mathcal{F}^2_\varphi \to \mathcal{F}^2_\varphi$ denote the orthogonal projections onto $W_I$ and $W_S$, respectively.

1. **Biorthogonal basis of $W_I$:**  
   For all $i, j \in I_R$, since $k_j \in W_I$ and $P_I$ is self-adjoint with $P_I k_j = k_j$,
   $$
   \langle k_j, P_I k^*_i\rangle = \langle P_I k_j, k^*_i\rangle = \langle k_j, k^*_i\rangle = \delta_{ij}.
   $$
   Therefore $\{k_i : i \in I_R\}$ is linearly independent (if $\sum_{j \in I_R} c_j k_j = 0$, taking the inner product with $P_I k^*_i$ gives $c_i = 0$), hence forms a basis of $W_I$ with $\dim_{\mathbb{C}} W_I = \# I_R$, and $\{P_I k^*_i : i \in I_R\} \subseteq W_I$ is its dual (biorthogonal) basis. In particular, for any linear endomorphism $L : W_I \to W_I$, its matrix entries in the basis $\{k_i\}_{i \in I_R}$ are $L_{ij} = \langle L k_j, P_I k^*_i\rangle$, so its trace is given by
   $$
   \operatorname{tr}(L) = \sum_{i \in I_R} \langle L k_i, P_I k^*_i\rangle.
   $$

2. **Upper trace bound $\operatorname{tr}(T) \le \dim_{\mathbb{C}} W_S \le \# S_{R+\rho}$ (NOTEBOOK N-14):**  
   Define the linear endomorphism $T : W_I \to W_I$ by $T v := P_I(P_S v)$.
   - *Self-adjointness:* For all $u, v \in W_I$, since $P_I u = u$, $P_I v = v$, and $P_I, P_S$ are self-adjoint projections ($P_S = P_S^* = P_S^2$),
     $$
     \langle T u, v\rangle = \langle P_I P_S u, v\rangle = \langle P_S u, P_I v\rangle = \langle P_S u, v\rangle = \langle P_S u, P_S v\rangle = \langle u, P_S v\rangle = \langle u, P_I P_S v\rangle = \langle u, T v\rangle.
     $$
   - *Positive contraction ($0 \le T \le I_{W_I}$):* For every $v \in W_I$,
     $$
     0 \le \langle T v, v\rangle = \langle P_S v, P_S v\rangle = \|P_S v\|_2^2 \le \|v\|_2^2.
     $$
   - *Rank bound:* $T = (P_I|_{W_S}) \circ (P_S|_{W_I})$ factors through $W_S$, so $\operatorname{range}(T) \subseteq P_I(W_S)$, whence
     $$
     \operatorname{rank}(T) = \dim_{\mathbb{C}}(\operatorname{range} T) \le \dim_{\mathbb{C}} W_S \le \# S_{R+\rho}.
     $$
   - *Spectral theorem on finite-dimensional $W_I$:* Since $T$ is self-adjoint on the finite-dimensional inner product space $W_I$, $W_I$ has an orthonormal eigenbasis $\{e_1, \dots, e_n\}$ ($n = \# I_R$) with real eigenvalues $\lambda_1, \dots, \lambda_n$ (`LinearMap.IsSymmetric.eigenvectorBasis`). For each $r$, $\lambda_r = \langle T e_r, e_r\rangle \in [0, 1]$, and $\operatorname{range}(T) = \operatorname{span}\{e_r : \lambda_r \ne 0\}$ has dimension $\#\{r : \lambda_r \ne 0\} = \operatorname{rank}(T)$. Consequently, $\operatorname{tr}(T) \in \mathbb{R}$ and
     $$
     \operatorname{tr}(T) = \sum_{r=1}^n \lambda_r = \sum_{r : \lambda_r \ne 0} \lambda_r \le \sum_{r : \lambda_r \ne 0} 1 = \operatorname{rank}(T) \le \dim_{\mathbb{C}} W_S \le \# S_{R+\rho}.
     $$

3. **Lower trace bound (restoring $P_I$, NOTEBOOK N-14):**  
   Using the biorthogonal basis trace formula and $\langle k_i, P_I k^*_i\rangle = 1$,
   $$
   \operatorname{tr}(T)
   = \sum_{i \in I_R} \langle P_I P_S k_i, P_I k^*_i\rangle
   = \sum_{i \in I_R} \Bigl(1 + \langle P_I(P_S k_i - k_i), P_I k^*_i\rangle\Bigr)
   = \sum_{i \in I_R} \Bigl(1 + \langle P_S k_i - k_i, P_I k^*_i\rangle\Bigr),
   $$
   where we used $P_I^* P_I = P_I^2 = P_I$. Since $\operatorname{tr}(T)$ is real, taking real parts and applying Cauchy–Schwarz together with $\|P_I k^*_i\|_2 \le \|k^*_i\|_2 \le M_I$ gives
   $$
   \operatorname{tr}(T)
   \ge \sum_{i \in I_R} \Bigl(1 - \bigl|\langle P_S k_i - k_i, P_I k^*_i\rangle\bigr|\Bigr)
   \ge \sum_{i \in I_R} \Bigl(1 - M_I\,\|k_i - P_S k_i\|_2\Bigr).
   $$

---

### Step 5: Exponential Tail Estimate via Theorem B (NOTEBOOK N-15)

Fix any $i \in I_R = I \cap B(z, R)$. By Step 2, $k_i$ has the unconditionally convergent frame expansion
$$
k_i = \sum_{s \in S} e^{-\varphi(s)} k_i(s)\,\tilde{k}_s \qquad \text{in }\mathcal{F}^2_\varphi.
$$
Split this sum at $S_{R+\rho}$ and set
$$
v_i := \sum_{s \in S_{R+\rho}} e^{-\varphi(s)} k_i(s)\,\tilde{k}_s \in W_S.
$$
Because $P_S k_i$ is the unique closest point in $W_S$ to $k_i$,
$$
\|k_i - P_S k_i\|_2 \le \|k_i - v_i\|_2
= \left\|\sum_{s \in S \setminus S_{R+\rho}} e^{-\varphi(s)} k_i(s)\,\tilde{k}_s\right\|_2
\le \sum_{s \in S \setminus S_{R+\rho}} \bigl|e^{-\varphi(s)} k_i(s)\bigr|\,\|\tilde{k}_s\|_2.
$$
Every $s \in S \setminus S_{R+\rho}$ satisfies $|s - z| \ge R + \rho$, whereas $|i - z| < R$; hence by the triangle inequality,
$$
|s - i| \ge |s - z| - |i - z| > (R + \rho) - R = \rho.
$$
Substituting the Theorem B decay bound $\bigl|e^{-\varphi(s)} k_i(s)\bigr| \le C_B e^{-\varepsilon_B |s - i|}$ and the dual-frame norm bound $\|\tilde{k}_s\|_2 \le \sqrt{C_B}/A$ (writing $C_1 := C_B^{3/2}/A$, restoring the missing constant of NOTEBOOK N-15):
$$
\|k_i - P_S k_i\|_2 \le C_1 \sum_{\substack{s \in S \\ |s - i| > \rho}} e^{-\varepsilon_B |s - i|}.
$$

**Bounding the exponential tail sum over a $\delta_S$-separated set $S$:**  
Let $\delta_S > 0$ be the separation constant of $S$ (`hsep`). Decompose $\{s \in S : |s - i| > \rho\} = \bigsqcup_{n=0}^\infty A_n$ into unit annuli
$$
A_n := \{s \in S : \rho + n < |s - i| \le \rho + n + 1\} \subseteq S \cap B(i, \rho + n + 2).
$$
By `BOC.ncard_inter_ball_le_of_sep'`, for every $n \in \mathbb{N}$:
$$
\# A_n \le \left(\frac{2(\rho + n + 2)}{\delta_S} + 1\right)^2 \le C_2\bigl(\rho^2 + n^2 + 1\bigr),
$$
with a constant $C_2$ depending only on $\delta_S$ (e.g., $C_2 = 3(2/\delta_S + 1)^2 \cdot 4$ after $(a + b + c)^2 \le 3(a^2 + b^2 + c^2)$). Therefore
$$
\sum_{\substack{s \in S \\ |s - i| > \rho}} e^{-\varepsilon_B |s - i|}
\le \sum_{n=0}^\infty (\# A_n)\,e^{-\varepsilon_B(\rho + n)}
\le C_2\,e^{-\varepsilon_B \rho} \sum_{n=0}^\infty (\rho^2 + n^2 + 1)\,e^{-\varepsilon_B n}
\le C_3 (\rho^2 + 1)\,e^{-\varepsilon_B \rho},
$$
where $C_3 := C_2 \sum_{n=0}^\infty (n^2 + 1) e^{-\varepsilon_B n} < \infty$ depends **only on $\delta_S$ and $\varepsilon_B$** (independent of $i, z, R, \rho$).

Since $(\rho^2 + 1) e^{-\varepsilon_B \rho} \to 0$ as $\rho \to \infty$, for every target tolerance $\varepsilon \in (0, 1)$ there exists $\rho = \rho(\varepsilon) > 0$ (independent of $z \in \mathbb{C}$ and $R > 0$) such that
$$
M_I C_1 C_3 (\rho^2 + 1) e^{-\varepsilon_B \rho} \le \varepsilon,
$$
and hence $M_I \|k_i - P_S k_i\|_2 \le \varepsilon$ for every $i \in I_R$.

Combining the upper and lower trace bounds of Step 4 yields the fundamental counting comparison:
$$
(1 - \varepsilon)\,\#\bigl(I \cap B(z, R)\bigr) \le \operatorname{tr}(T) \le \#\bigl(S \cap B(z, R + \rho)\bigr)
\qquad \forall\,z \in \mathbb{C},\;\forall\,R > 0.
\tag{$\dagger$}
$$

---

### Step 6: Passage from Disc Counts $(\dagger)$ to Both $D^+_\varphi$ and $D^-_\varphi$

Fix $\varepsilon \in (0, 1)$ and let $\rho = \rho(\varepsilon) > 0$ satisfy $(\dagger)$.

**Uniform measure ratio on concentric discs.**  
For every $z \in \mathbb{C}$ and $R > 0$:
- $\mu(B(z, R)) \ge m\,\sigma(B(z, R)) = m\pi R^2 > 0$, and $\mu(B(z, R)) \le M\pi R^2 < \infty$;
- $\mu(B(z, R + \rho) \setminus B(z, R)) \le M\,\sigma(B(z, R + \rho) \setminus B(z, R)) = M\pi\bigl((R + \rho)^2 - R^2\bigr) = M\pi(2 R\rho + \rho^2)$.

Hence
$$
\frac{\mu(B(z, R + \rho))}{\mu(B(z, R))}
= 1 + \frac{\mu(B(z, R + \rho) \setminus B(z, R))}{\mu(B(z, R))}
\le 1 + \frac{M}{m}\left(\frac{2\rho}{R} + \frac{\rho^2}{R^2}\right) =: \alpha(R),
$$
uniformly in $z \in \mathbb{C}$, with $\alpha(R) \to 1$ as $R \to \infty$.

**Comparing `densityQuot`.**  
Passing to $\mathbb{R}_{\ge 0}^\infty$ in $(\dagger)$ (noting $I \cap B(z, R)$ and $S \cap B(z, R + \rho)$ are finite so `encard` coincides with `ncard`) and dividing by $\mu(B(z, R)) \in (0, \infty)$:
$$
\begin{aligned}
\mathrm{ofReal}(1 - \varepsilon)\,\mathrm{densityQuot}\,\mu\,I\,R\,z
&= \frac{\mathrm{ofReal}(1 - \varepsilon)\,(I \cap B(z, R)).\mathrm{encard}}{\mu(B(z, R))} \\
&\le \frac{(S \cap B(z, R + \rho)).\mathrm{encard}}{\mu(B(z, R + \rho))}\cdot\frac{\mu(B(z, R + \rho))}{\mu(B(z, R))} \\
&\le \mathrm{ofReal}(\alpha(R))\,\mathrm{densityQuot}\,\mu\,S\,(R + \rho)\,z.
\end{aligned}
$$

1. **Upper uniform density ($D^+_\varphi(I) \le D^+_\varphi(S)$):**  
   Take $\sup_{z \in \mathbb{C}}$ on both sides:
   $$
   \mathrm{ofReal}(1 - \varepsilon)\,\sup_{z \in \mathbb{C}}\mathrm{densityQuot}\,\mu\,I\,R\,z
   \le \mathrm{ofReal}(\alpha(R))\,\sup_{z \in \mathbb{C}}\mathrm{densityQuot}\,\mu\,S\,(R + \rho)\,z.
   $$
   Now take $\limsup_{R \to \infty}$. For any fixed $\delta > 0$, eventually $\alpha(R) \le 1 + \delta$; since multiplication by $\mathrm{ofReal}(1 + \delta) \in (0, \infty)$ is an order isomorphism of $\mathbb{R}_{\ge 0}^\infty$ (hence commutes with `limsup` even when the density is $0$ or $\infty$), and translation $R \mapsto R + \rho$ preserves the `atTop` filter (so $\limsup_{R \to \infty} g(R + \rho) = \limsup_{R \to \infty} g(R)$), we get $\mathrm{ofReal}(1 - \varepsilon)\,\mathrm{upperDensity}\,\mu\,I \le \mathrm{ofReal}(1 + \delta)\,\mathrm{upperDensity}\,\mu\,S$. Letting $\delta \downarrow 0$ gives
   $$
   \mathrm{ofReal}(1 - \varepsilon)\,\mathrm{upperDensity}\,\mu\,I \le \mathrm{upperDensity}\,\mu\,S.
   $$
   Since $\varepsilon \in (0, 1)$ is arbitrary, letting $\varepsilon \downarrow 0$ yields $\mathrm{upperDensity}\,\mu\,I \le \mathrm{upperDensity}\,\mu\,S$.

2. **Lower uniform density ($D^-_\varphi(I) \le D^-_\varphi(S)$):**  
   Take $\inf_{z \in \mathbb{C}}$ on both sides:
   $$
   \mathrm{ofReal}(1 - \varepsilon)\,\inf_{z \in \mathbb{C}}\mathrm{densityQuot}\,\mu\,I\,R\,z
   \le \mathrm{ofReal}(\alpha(R))\,\inf_{z \in \mathbb{C}}\mathrm{densityQuot}\,\mu\,S\,(R + \rho)\,z.
   $$
   Taking $\liminf_{R \to \infty}$ via the exact same $\alpha(R) \le 1 + \delta$ order-isomorphism trick and invariance of `liminf` under the shift $R \mapsto R + \rho$ gives
   $$
   \mathrm{ofReal}(1 - \varepsilon)\,\mathrm{lowerDensity}\,\mu\,I \le \mathrm{lowerDensity}\,\mu\,S.
   $$
   Letting $\varepsilon \downarrow 0$ yields $\mathrm{lowerDensity}\,\mu\,I \le \mathrm{lowerDensity}\,\mu\,S$. $\blacksquare$
