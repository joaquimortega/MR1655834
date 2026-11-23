# M04 — Basic Necessary Conditions for Sampling and Interpolation: Propositions 1–3 (`BeurlingDensity.BasicNecessary`)

- **Lean file:** `BeurlingDensity/BasicNecessary.lean`
- **Namespace:** `BD`
- **Paper reference:** §3, Propositions 1, 2, and 3 (pp. 253–254).
- **Notebook cross-references:**
  - **N-07** (Proposition 1 requires uniform peak functions in $\mathcal{F}^p_\varphi$, supplied by `exists_uniform_peak` in M03);
  - **N-08** (Proposition 2 omitted proof repaired via the $\eta_0$-overlap-safe argument; non-circular finiteness of `interpConst` via OMT on the graph-norm Banach space; strict `< M_Γ` vs non-strict `≤ K` slip in Proposition 3; missing Lemma 2 numbering).

---

## 1. Dependencies

| Source | Declarations used | Role |
|---|---|---|
| `BD` (M00: `Defs.lean`) | `IsBoundedLapWeight`, `fockNorm`, `MemFock`, `seqNorm`, `IsSampling`, `IsInterpolating`, `interpConst`, `IsSeparated`, `IsFiniteUnionSeparated` | Target predicates |
| `BD` (M02: `LocalEstimates.lean`) | `lemma1_pointwise`, `lemma1_lipschitz`, `plancherel_polya`, `local_oscillation_sum`, `fock_tsum_memFock` | `⇐` direction of Prop 1 (`plancherel_polya`); Lipschitz oscillation for Props 1, 2 ($p = \infty$), 3; local oscillation sum (3.4) for Prop 2 ($p < \infty$); completeness of $\mathcal{F}^p_\varphi$ for `interpConst_lt_top` |
| `BD` (M03: `BergmanAndDbar.lean`) | `exists_uniform_peak` | Uniform peak functions $f_z \in \mathcal{F}^p_\varphi$ ($f_z(z) = e^{\varphi(z)}$, $\|f_z\|_{\varphi, p} \le K_0$) in Prop 1 |
| Mathlib | `zorn_subset_nonempty`, `lp`, `CompleteSpace`, `NormedAddCommGroup.completeSpace_of_summable_imp_tendsto`, `lp.norm_apply_le_norm`, `ContinuousLinearMap.isOpenMap`, `IsOpenMap.exists_ball_subset` / `ContinuousLinearMap.exists_preimage_norm_le`, `csInf_le`, `Real.floor`, `Finset.card_le_of_injOn` | Maximal $\delta$-separated subset in Prop 2; Banach space $\ell^p(\Gamma)$ and Open Mapping Theorem on the graph-norm space $X$ in `interpConst_lt_top`; grid coloring in Prop 1 |

---

## 2. Detailed Proofs

### 2.1 Proposition 1 (p. 253, N-07)

```lean
theorem prop1 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (Γ : Set ℂ) :
    (∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f) ↔
      IsFiniteUnionSeparated Γ
```

**Detailed proof.**

**($\Leftarrow$):** Immediate from `plancherel_polya` (M02).

**($\Rightarrow$):** Assume there exists $C \in \mathbb{R}_{\ge 0}$ such that `seqNorm φ p Γ f ≤ C * fockNorm φ p f` for every $f \in \mathcal{F}^p_\varphi$. Let $q := p.\mathrm{toReal} \ge 1$.

1. **Uniformly bounded point count in small balls (using `exists_uniform_peak`, N-07):**
   By `exists_uniform_peak` (M03), there exists $K_0 \in \mathbb{R}_{> 0}$ (independent of $z$) such that for every $z \in \mathbb{C}$, there is $f_z \in \mathcal{F}^p_\varphi$ with $f_z(z) = e^{\varphi(z)}$ and $\|f_z\|_{\varphi, p} \le K_0$.
   By `lemma1_lipschitz` (M02, $r = 1$), there exists $C_1 = C_1(M) > 0$ such that for all $w \in D(z, 1)$:
   $$\big| |f_z(w)| e^{-\varphi(w)} - 1 \big| = \big| |f_z(w)| e^{-\varphi(w)} - |f_z(z)| e^{-\varphi(z)} \big| \le C_1 \|f_z\|_{\varphi, p}\,|w - z| \le C_1 K_0\,|w - z|.$$
   Set $r_0 := \min\!\big(1,\, \frac{1}{2 C_1 K_0}\big) > 0$. Then for every $w \in D(z, r_0)$,
   $$|f_z(w)| e^{-\varphi(w)} \ge \frac{1}{2}.$$
   Applying the Plancherel–Pólya hypothesis to $f_z$ and raising to the $q$-th power:
   $$\left(\frac{1}{2}\right)^q \cdot \big(\Gamma \cap D(z, r_0)\big).\mathrm{encard} \le \sum_{\gamma \in \Gamma \cap D(z, r_0)} \mathrm{ofReal}\big(|f_z(\gamma)| e^{-\varphi(\gamma)}\big)^q \le (\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,f_z)^q \le (C K_0)^q < \infty.$$
   Therefore, for EVERY $z \in \mathbb{C}$, $\Gamma \cap D(z, r_0)$ is finite and has cardinality at most
   $$N_0 := \lfloor (2 C K_0)^q \rfloor \in \mathbb{N}.$$

2. **4-color square-grid decomposition into $4 N_0$ uniformly separated sets:**
   Set $s := r_0 / 2 > 0$. Partition $\mathbb{C}$ into the pairwise disjoint half-open squares
   $$Q_{a, b} := \big\{ w \in \mathbb{C} : a s \le \mathrm{Re}\,w < (a + 1) s \;\wedge\; b s \le \mathrm{Im}\,w < (b + 1) s \big\}, \qquad (a, b) \in \mathbb{Z}^2.$$
   Each square $Q_{a, b}$ has center $z_{a, b} = (a + \tfrac{1}{2}) s + i(b + \tfrac{1}{2}) s$ and satisfies $|w - z_{a, b}| \le \frac{\sqrt{2}}{2} s < s < r_0$ for all $w \in Q_{a, b}$; thus $Q_{a, b} \subseteq D(z_{a, b}, r_0)$, whence
   $$\#(\Gamma \cap Q_{a, b}) \le N_0 \qquad \forall (a, b) \in \mathbb{Z}^2.$$
   For each $(a, b) \in \mathbb{Z}^2$, choose a bijection (enumeration) of the finite set $\Gamma \cap Q_{a, b}$ with $\mathrm{Fin}\,(\#(\Gamma \cap Q_{a, b}))$, writing its elements as $x_{a, b, 0}, \dots, x_{a, b, m(a, b) - 1}$ ($m(a, b) \le N_0$).

   Partition $\mathbb{Z}^2$ into $4$ parity classes indexed by $c = (c_1, c_2) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$:
   $$P_c := \big\{ (a, b) \in \mathbb{Z}^2 : a \bmod 2 = c_1 \;\wedge\; b \bmod 2 = c_2 \big\}.$$
   Observe that for any two **distinct** pairs $(a, b) \ne (a', b')$ in the SAME parity class $P_c$, either $|a - a'| \ge 2$ or $|b - b'| \ge 2$. Therefore, for any $w \in Q_{a, b}$ and $w' \in Q_{a', b'}$, either $|\mathrm{Re}\,w - \mathrm{Re}\,w'| \ge s$ or $|\mathrm{Im}\,w - \mathrm{Im}\,w'| \ge s$, whence
   $$\mathrm{dist}(w, w') \ge s > 0.$$
   Now index $n := 4 N_0$ subsets by $(c, j) \in (\mathrm{Fin}\,2 \times \mathrm{Fin}\,2) \times \mathrm{Fin}\,N_0 \simeq \mathrm{Fin}\,(4 N_0)$:
   $$\Gamma_{c, j} := \big\{ x_{a, b, j} : (a, b) \in P_c \text{ and } j < m(a, b) \big\}.$$
   - **Uniform separation:** For each fixed $(c, j)$, $\Gamma_{c, j}$ picks at most one point from each square $Q_{a, b}$ with $(a, b) \in P_c$. Hence any two distinct points of $\Gamma_{c, j}$ lie in distinct squares of the same parity class $P_c$, so their distance is $\ge s > 0$. Thus `IsSeparated (Γ_{c, j})`.
   - **Covering $\Gamma$:** Every $\gamma \in \Gamma$ belongs to a unique square $Q_{a, b}$ (with $a = \lfloor \mathrm{Re}\,\gamma / s \rfloor$, $b = \lfloor \mathrm{Im}\,\gamma / s \rfloor$), hence equals $x_{a, b, j}$ for some $j < m(a, b) \le N_0$, and therefore lies in $\Gamma_{(a \bmod 2,\, b \bmod 2),\, j}$. (If $N_0 = 0$, then $\Gamma = \emptyset = \bigcup_{i : \mathrm{Fin}\,0} \Gamma_i$.)
   Hence `IsFiniteUnionSeparated Γ`. $\square$

---

### 2.2 Proposition 2: Extracting a uniformly separated sampling subsequence ($\eta_0$-overlap-safe proof, N-08 item 2)

```lean
theorem prop2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hS : IsSampling φ p Γ) :
    ∃ Γ' ⊆ Γ, IsSeparated Γ' ∧ IsSampling φ p Γ'
```

**Detailed proof.**
Unpack `hS`: there exists $C \in \mathbb{R}_{\ge 0}$, $C > 0$, such that for all $f \in \mathcal{F}^p_\varphi$:
- `(p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f ≤ fockNorm φ p f)`, and
- `fockNorm φ p f ≤ C * seqNorm φ p Γ f`.

We first recall the **Maximal $\delta$-separated subset lemma**: for any $\Gamma \subseteq \mathbb{C}$ and any $\delta > 0$, the family
$$\mathcal{S}_\delta := \{ A \subseteq \Gamma : \forall a \in A,\; \forall b \in A,\; a \ne b \implies \delta \le \mathrm{dist}(a, b) \}$$
is nonempty ($\emptyset \in \mathcal{S}_\delta$), and the union of any nonempty chain in $\mathcal{S}_\delta$ (ordered by $\subseteq$) again lies in $\mathcal{S}_\delta$ (since any two points of the union lie in a common member of the chain). By Zorn's lemma (`zorn_subset_nonempty`), there exists a maximal $\Gamma' \in \mathcal{S}_\delta$. By maximality:
$$\forall \gamma \in \Gamma,\; \exists \gamma' \in \Gamma',\; \mathrm{dist}(\gamma, \gamma') < \delta$$
(for otherwise $\Gamma' \cup \{\gamma\} \in \mathcal{S}_\delta$ would strictly contain $\Gamma'$).

Now split into $p = \infty$ and $1 \le p < \infty$.

#### Case 1: $p = \infty$
Let $C_1 = C_1(M) > 0$ be the constant from `lemma1_lipschitz M 1` (M02). Set
$$\delta := \min\!\left(1,\; \frac{1}{2 C C_1}\right) > 0,$$
and choose a maximal $\delta$-separated subset $\Gamma' \subseteq \Gamma$. For every $f \in \mathcal{F}^\infty_\varphi$ and every $\gamma \in \Gamma$, pick $\gamma' \in \Gamma'$ with $\mathrm{dist}(\gamma, \gamma') < \delta \le 1$. By `lemma1_lipschitz` ($r = 1$):
$$|f(\gamma)| e^{-\varphi(\gamma)} \le |f(\gamma')| e^{-\varphi(\gamma')} + C_1 \delta \|f\|_{\varphi, \infty} \le \|f|\Gamma'\|_{\varphi, \infty} + \frac{1}{2 C}\|f\|_{\varphi, \infty}.$$
Taking $\sup_{\gamma \in \Gamma}$ and substituting into $\|f\|_{\varphi, \infty} \le C \|f|\Gamma\|_{\varphi, \infty}$ gives
$$\|f\|_{\varphi, \infty} \le C\|f|\Gamma'\|_{\varphi, \infty} + \frac{1}{2}\|f\|_{\varphi, \infty}.$$
Since $\|f\|_{\varphi, \infty} < \infty$, subtracting $\frac{1}{2}\|f\|_{\varphi, \infty}$ yields $\|f\|_{\varphi, \infty} \le (2 C)\,\|f|\Gamma'\|_{\varphi, \infty}$, proving `IsSampling φ ∞ Γ'` with constant $2 C > 0$.

#### Case 2: $1 \le p < \infty$ ($\eta_0$-overlap-safe proof, N-08 item 2)
Let $q := p.\mathrm{toReal} \ge 1$.
1. **Decompose $\Gamma$ FIRST via Proposition 1 (fixing $N$ and $\eta_0$ BEFORE choosing $\delta$!):**
   From `hS`, we have `seqNorm φ p Γ f ≤ C * fockNorm φ p f` for all $f \in \mathcal{F}^p_\varphi$. By **Proposition 1** (`prop1`), there exist $N \in \mathbb{N}$ and separated subsets $\Gamma_1, \dots, \Gamma_N$ (`Γs : Fin N → Set ℂ`) such that $\Gamma = \bigcup_{k : \mathrm{Fin}\,N} \Gamma_k$ and each $\Gamma_k$ is $\delta_k$-separated ($\delta_k > 0$).
   (Note: $N \ge 1$ automatically—indeed, if $\Gamma = \emptyset$, then `exists_uniform_peak` produces a nonzero $f \in \mathcal{F}^p_\varphi$ contradicting $0 < \|f\|_{\varphi, p} \le C \cdot 0 = 0$; even without proving $N \ge 1$, the empty case makes `Γ' = ∅` work trivially!)
   Define the **fixed** common separation threshold
   $$\eta_0 := \min\!\Big(\{1\} \cup \{\delta_k : k \in \mathrm{Fin}\,N\}\Big) > 0.$$
   Then EVERY $\Gamma_k$ is $\eta_0$-separated, and both $N$ and $\eta_0$ are **completely independent of $\delta$**.

2. **Apply `local_oscillation_sum` (M02) to each $\Gamma_k$ with fixed separation $\eta_0$:**
   For each $k \in \mathrm{Fin}\,N$, `local_oscillation_sum` (with separation $\eta_0$) produces a constant $L_k > 0$ (depending only on $M, p, \eta_0$) such that for every $0 \le \delta \le 1/2$, every map $q_k : \Gamma_k \to \mathbb{C}$ with $\mathrm{dist}(q_k(\gamma), \gamma) \le \delta$, and every $f \in \mathcal{F}^p_\varphi$:
   $$\sum_{\gamma \in \Gamma_k} \mathrm{ofReal}\big| |f(\gamma)|^q e^{-q\varphi(\gamma)} - |f(q_k(\gamma))|^q e^{-q\varphi(q_k(\gamma))} \big| \le \mathrm{ofReal}(L_k \delta)\,(\mathrm{fockNorm}\,\varphi\,p\,f)^q.$$
   Set $L := \sum_{k : \mathrm{Fin}\,N} L_k \ge 0$ (still independent of $\delta$!).

3. **Choose $\delta \le \eta_0 / 2$ small enough to absorb $L \delta$, and take a maximal $\delta$-separated $\Gamma' \subseteq \Gamma$:**
   Set
   $$\delta := \min\!\left(\frac{1}{2},\; \frac{\eta_0}{2},\; \frac{1}{2 C^q (L + 1)}\right) > 0,$$
   and let $\Gamma' \subseteq \Gamma$ be a maximal $\delta$-separated subset. By maximality, choose a map $q : \Gamma \to \Gamma'$ such that $\mathrm{dist}(q(\gamma), \gamma) < \delta$ for all $\gamma \in \Gamma$.

4. **KEY STEP — Injectivity of $q|_{\Gamma_k} : \Gamma_k \to \Gamma'$ for every $k$:**
   Because $\delta \le \eta_0 / 2$, if $\gamma_1, \gamma_2 \in \Gamma_k$ satisfy $q(\gamma_1) = q(\gamma_2) =: \gamma'$, then by the triangle inequality:
   $$\mathrm{dist}(\gamma_1, \gamma_2) \le \mathrm{dist}(\gamma_1, \gamma') + \mathrm{dist}(\gamma', \gamma_2) < \delta + \delta = 2\delta \le \eta_0.$$
   Since $\Gamma_k$ is $\eta_0$-separated, this forces $\gamma_1 = \gamma_2$!
   Thus $q|_{\Gamma_k} : \Gamma_k \to \Gamma'$ is **INJECTIVE** for every $k \in \mathrm{Fin}\,N$. Therefore, for every $f \in \mathcal{F}^p_\varphi$ and every $k \in \mathrm{Fin}\,N$:
   $$\sum_{\gamma \in \Gamma_k} \mathrm{ofReal}\big(|f(q(\gamma))|^q e^{-q\varphi(q(\gamma))}\big) \le \sum_{\gamma' \in \Gamma'} \mathrm{ofReal}\big(|f(\gamma')|^q e^{-q\varphi(\gamma')}\big) = (\mathrm{seqNorm}\,\varphi\,p\,\Gamma'\,f)^q!$$

5. **Conclude the sampling bounds for $\Gamma'$:**
   For every $f \in \mathcal{F}^p_\varphi$, summing over $k \in \mathrm{Fin}\,N$:
   $$(\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,f)^q \le \sum_{k : \mathrm{Fin}\,N} \sum_{\gamma \in \Gamma_k} \mathrm{ofReal}\big(|f(\gamma)|^q e^{-q\varphi(\gamma)}\big)$$
   $$\le \sum_{k : \mathrm{Fin}\,N} \sum_{\gamma \in \Gamma_k} \mathrm{ofReal}\big(|f(q(\gamma))|^q e^{-q\varphi(q(\gamma))}\big) + \sum_{k : \mathrm{Fin}\,N} \sum_{\gamma \in \Gamma_k} \mathrm{ofReal}\big| |f(\gamma)|^q e^{-q\varphi(\gamma)} - |f(q(\gamma))|^q e^{-q\varphi(q(\gamma))} \big|$$
   $$\le N\,(\mathrm{seqNorm}\,\varphi\,p\,\Gamma'\,f)^q + \mathrm{ofReal}(L \delta)\,(\mathrm{fockNorm}\,\varphi\,p\,f)^q.$$
   Multiply by $C^q$ and use $(\mathrm{fockNorm}\,\varphi\,p\,f)^q \le C^q\,(\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,f)^q$ and $C^q L \delta \le \frac{1}{2}$:
   $$(\mathrm{fockNorm}\,\varphi\,p\,f)^q \le C^q N\,(\mathrm{seqNorm}\,\varphi\,p\,\Gamma'\,f)^q + \frac{1}{2}\,(\mathrm{fockNorm}\,\varphi\,p\,f)^q.$$
   Because $\mathrm{fockNorm}\,\varphi\,p\,f < \infty$, subtracting $\frac{1}{2}(\mathrm{fockNorm}\,\varphi\,p\,f)^q$ and taking $(1/q)$-th powers gives
   $$\mathrm{fockNorm}\,\varphi\,p\,f \le (2 N)^{1/q} C\,\mathrm{seqNorm}\,\varphi\,p\,\Gamma'\,f.$$
   On the other hand, since $\Gamma' \subseteq \Gamma$, we immediately have $\mathrm{seqNorm}\,\varphi\,p\,\Gamma'\,f \le \mathrm{seqNorm}\,\varphi\,p\,\Gamma\,f \le C\,\mathrm{fockNorm}\,\varphi\,p\,f$.
   Setting $C' := \max\big(C,\, ((2 N + 1)^{1/q} C).\mathrm{toNNReal}\big) > 0$ gives `IsSampling φ p Γ'`. $\square$

---

### 2.3 Non-circular finiteness of the interpolation constant (p. 254, N-08 item 3)

```lean
theorem interpConst_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hI : IsInterpolating φ p Γ) :
    interpConst φ p Γ < ∞
```

**Detailed proof (Open Mapping Theorem on the graph-norm Banach space $X$).**
As explained in **NOTEBOOK N-08 (item 3)**, one cannot apply the Open Mapping Theorem directly to the restriction map $R : \mathcal{F}^p_\varphi \to \ell^p_\varphi(\Gamma)$ before proving Proposition 3, because for $p < \infty$ we do not yet know that $R(\mathcal{F}^p_\varphi) \subseteq \ell^p_\varphi(\Gamma)$. Instead we work on the graph of $R$:

1. **Banach space structure on $\mathcal{F}^p_\varphi$:**
   Package $F := \{f : \mathbb{C} \to \mathbb{C} \mid \mathrm{MemFock}\,\varphi\,p\,f\}$ as a complex normed vector space (`NormedAddCommGroup`, `NormedSpace ℂ`) with norm $\|f\|_F := (\mathrm{fockNorm}\,\varphi\,p\,f).\mathrm{toReal}$.
   - Positivity/definiteness: if $\|f\|_F = 0$, then `lemma1_pointwise` gives $|f(z)| e^{-\varphi(z)} \le C \cdot 0 = 0$ for every $z \in \mathbb{C}$, so $f = 0$.
   - Triangle inequality and homogeneity follow from `eLpNorm_add_le` / `eLpNorm_const_smul` (for $1 \le p < \infty$) and pointwise triangle/homogeneity under `⨆ z` (for $p = \infty$).
   - **Completeness (`CompleteSpace F`):** By `NormedAddCommGroup.completeSpace_of_summable_imp_tendsto` (a normed group is complete iff every absolutely convergent series converges), given `fs : ℕ → F` with `Summable (fun k ↦ ‖fs k‖_F)`, we have `∑' k, fockNorm φ p (fs k) < ∞`. Then `fock_tsum_memFock` (M02) gives $S(z) = \sum'_k f_k(z) \in F$ and, applying `fock_tsum_memFock` to the tails $k \ge N$,
     $$\left\|S - \sum_{k < N} f_k\right\|_F = \left\|\sum'_{k \ge N} f_k\right\|_F \le \sum'_{k \ge N} \|f_k\|_F \xrightarrow{N \to \infty} 0!$$
     Hence $F$ is a Banach space!

2. **Banach space structure on $Y := \ell^p(\Gamma)$:**
   Use Mathlib's `Y := lp (fun _ : Γ ↦ ℂ) p` (with `haveI : Fact (1 ≤ p) := ⟨hp⟩`), which is already a `NormedAddCommGroup`, `NormedSpace ℂ`, and `CompleteSpace` for all $1 \le p \le \infty$!
   Check the exact isometric match between `Y` and `seqNorm φ p Γ`: for any $a : \mathbb{C} \to \mathbb{C}$, setting $b(\gamma) := a(\gamma) e^{-\varphi(\gamma)}$ for $\gamma \in \Gamma$:
   - `seqNorm φ p Γ a < ∞` $\iff$ `Memℓp b p`;
   - when finite, `‖(⟨b, hb⟩ : Y)‖ = (seqNorm φ p Γ a).toReal`!

3. **Closed graph-norm Banach space $X \subseteq F \times Y$:**
   Equip $F \times Y$ with the product norm $\|(f, b)\| := \max(\|f\|_F, \|b\|_Y)$ (complete since $F$ and $Y$ are Banach spaces). Define the $\mathbb{C}$-linear subspace
   $$X := \Big\{ (f, b) \in F \times Y : \forall \gamma \in \Gamma,\; f(\gamma) e^{-\varphi(\gamma)} = b(\gamma) \Big\}.$$
   **Closedness of $X$ in $F \times Y$:** For each fixed $\gamma \in \Gamma$:
   - the map $(f, b) \mapsto f(\gamma) e^{-\varphi(\gamma)}$ is continuous on $F \times Y$ by `lemma1_pointwise` ($|f(\gamma) e^{-\varphi(\gamma)}| \le C_0 \|f\|_F$);
   - the map $(f, b) \mapsto b(\gamma)$ is continuous on $F \times Y$ by `lp.norm_apply_le_norm` ($|b(\gamma)| \le \|b\|_Y$).
   Hence $X = \bigcap_{\gamma \in \Gamma} \{(f, b) \in F \times Y : f(\gamma) e^{-\varphi(\gamma)} - b(\gamma) = 0\}$ is an intersection of closed sets, hence closed in the Banach space $F \times Y$, hence itself a Banach space (`IsClosed.completeSpace_coe`)!

4. **Surjective bounded linear projection $T : X \toL[\mathbb{C}] Y$:**
   Define $T(f, b) := b$.
   - Clearly $T$ is $\mathbb{C}$-linear and $\|T(f, b)\|_Y = \|b\|_Y \le \max(\|f\|_F, \|b\|_Y) = \|(f, b)\|_X$, so $T$ is a continuous linear map with $\|T\| \le 1$.
   - **Surjectivity of $T$:** Given any $b \in Y = \ell^p(\Gamma)$, define $a : \mathbb{C} \to \mathbb{C}$ by $a(z) := b(\langle z, hz \rangle)\,e^{\varphi(z)}$ if $hz : z \in \Gamma$, and $0$ otherwise. Then $\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,a = \mathrm{ofReal}(\|b\|_Y) < \infty$. By `hI : IsInterpolating φ p Γ`, there exists $f \in \mathcal{F}^p_\varphi$ with $f(\gamma) = a(\gamma) = b(\gamma) e^{\varphi(\gamma)}$ for all $\gamma \in \Gamma$. Thus $(f, b) \in X$ and $T(f, b) = b$!

5. **Open Mapping Theorem (`ContinuousLinearMap.isOpenMap`):**
   Since $X$ and $Y$ are Banach spaces and $T : X \toL[\mathbb{C}] Y$ is surjective, the Open Mapping Theorem (`T.isOpenMap hT_surj`) implies that $T(B_X(0, 1))$ is an open neighborhood of $0$ in $Y$. Hence there exists $r > 0$ such that
   $$B_Y(0, r) \subseteq T\big(B_X(0, 1)\big).$$
   Set $M_0 := \mathrm{ENNReal.ofReal}(2 / r) < \infty$. We verify that $M_0$ belongs to the defining set of `interpConst φ p Γ`:
   Let $a : \mathbb{C} \to \mathbb{C}$ satisfy $\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,a < \infty$, and let $b \in Y$ be the corresponding weighted sequence $b(\gamma) = a(\gamma) e^{-\varphi(\gamma)}$ (so $\|b\|_Y = (\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,a).\mathrm{toReal}$).
   - If $\|b\|_Y = 0$: then $a(\gamma) = 0$ for all $\gamma \in \Gamma$, so $f \equiv 0$ satisfies $f \in \mathcal{F}^p_\varphi$, $f|\Gamma = a|\Gamma$, and $0 \le M_0 \cdot 0$.
   - If $\|b\|_Y > 0$: set $\lambda := \frac{r}{2\|b\|_Y} > 0$, so $\|\lambda \cdot b\|_Y = \frac{r}{2} < r$, i.e. $\lambda \cdot b \in B_Y(0, r)$. Pick $(\tilde f, \lambda \cdot b) \in B_X(0, 1)$ with $T(\tilde f, \lambda \cdot b) = \lambda \cdot b$; then $\|\tilde f\|_F \le \|(\tilde f, \lambda \cdot b)\|_X < 1$. Setting $f := \lambda^{-1} \tilde f \in \mathcal{F}^p_\varphi$, we have for all $\gamma \in \Gamma$:
     $$f(\gamma) = \lambda^{-1} \tilde f(\gamma) = \lambda^{-1}(\lambda b(\gamma) e^{\varphi(\gamma)}) = a(\gamma),$$
     and
     $$\|f\|_F = \lambda^{-1} \|\tilde f\|_F \le \frac{2\|b\|_Y}{r} = \frac{2}{r}\,(\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,a).\mathrm{toReal},$$
     hence $\mathrm{fockNorm}\,\varphi\,p\,f \le M_0 \cdot \mathrm{seqNorm}\,\varphi\,p\,\Gamma\,a$!
   Therefore `interpConst φ p Γ ≤ M_0 < ∞`. $\square$

---

### 2.4 Proposition 3: Every interpolating sequence is uniformly separated (p. 254, N-08 item 4)

```lean
theorem prop3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (hI : IsInterpolating φ p Γ) :
    IsSeparated Γ
```

**Detailed proof.**
1. **Pick a finite interpolation constant $K$ (N-08 item 4):**
   By `interpConst_lt_top`, $s := \mathrm{interpConst}\,\varphi\,p\,\Gamma < \infty$. Since $s = \inf S$ where $S$ is the set of valid interpolation constants in $\mathbb{R}_{\ge 0}^\infty$ and $s < \infty$, there exists $K_e \in S$ with $K_e < \infty$ (otherwise $S \subseteq \{\infty\}$ would imply $\inf S = \infty$). Set $K := \max(K_e.\mathrm{toReal}, 1) \ge 1 > 0$. Then for every $a : \mathbb{C} \to \mathbb{C}$ with $\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,a < \infty$, there exists $f \in \mathcal{F}^p_\varphi$ with $f|\Gamma = a|\Gamma$ and
   $$(\mathrm{fockNorm}\,\varphi\,p\,f).\mathrm{toReal} \le K\,(\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,a).\mathrm{toReal}.$$
   *(This cleanly avoids the paper's strict-inequality slip `‖f‖ < M_Γ`, NOTEBOOK N-08 item 4.)*
2. **Separation constant $\delta$:**
   Let $C_1 = C_1(M) > 0$ be the constant from `lemma1_lipschitz M 1` (M02). Set
   $$\delta := \min\!\left(1,\; \frac{1}{C_1 K}\right) > 0.$$
   Take any two distinct points $a, b \in \Gamma$ ($a \ne b$). If $\mathrm{dist}(a, b) \ge 1$, then $\mathrm{dist}(a, b) \ge \delta$ immediately.
3. **Kronecker delta datum at $a$:**
   Assume $\mathrm{dist}(a, b) < 1$. Define $d : \mathbb{C} \to \mathbb{C}$ by
   $$d(z) := \begin{cases} (e^{\varphi(a)} : \mathbb{C}) & z = a, \\ 0 & z \ne a. \end{cases}$$
   Because $a \in \Gamma$, the weighted sequence norm of $d$ on $\Gamma$ is **exactly $1$** for ALL $1 \le p \le \infty$:
   - if $p = \infty$: $\sup_{\gamma \in \Gamma} |d(\gamma)| e^{-\varphi(\gamma)} = |e^{\varphi(a)}| e^{-\varphi(a)} = 1$;
   - if $1 \le p < \infty$: $\big(\sum_{\gamma \in \Gamma} (|d(\gamma)| e^{-\varphi(\gamma)})^q\big)^{1/q} = (1^q)^{1/q} = 1$.
   Thus $\mathrm{seqNorm}\,\varphi\,p\,\Gamma\,d = 1 < \infty$.
4. **Apply interpolation and Lemma 1:**
   By choice of $K$, there exists $f \in \mathcal{F}^p_\varphi$ with $f(a) = e^{\varphi(a)}$, $f(b) = 0$ (since $b \in \Gamma$ and $b \ne a$), and $(\mathrm{fockNorm}\,\varphi\,p\,f).\mathrm{toReal} \le K \cdot 1 = K$.
   Applying `lemma1_lipschitz` ($r = 1$) to $f$ at $a$ and $b$ (valid since $\mathrm{dist}(a, b) < 1 \le 1$):
   $$1 = |1 - 0| = \big| |f(a)| e^{-\varphi(a)} - |f(b)| e^{-\varphi(b)} \big| \le C_1\,(\mathrm{fockNorm}\,\varphi\,p\,f).\mathrm{toReal}\,\mathrm{dist}(a, b) \le C_1 K\,\mathrm{dist}(a, b).$$
   Dividing by $C_1 K > 0$ yields $\mathrm{dist}(a, b) \ge \frac{1}{C_1 K} \ge \delta$. Hence `IsSeparated Γ`. $\square$
