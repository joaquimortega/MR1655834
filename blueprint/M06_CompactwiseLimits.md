# M06 — Beurling Compactwise Limits, Lemma 3, and Theorem 3

**Lean file:** [`BeurlingDensity/CompactwiseLimits.lean`](../BeurlingDensity/CompactwiseLimits.lean)  
**Paper reference:** J. Ortega-Cerdà & K. Seip, *Beurling-type density theorems for weighted $L^p$ spaces of entire functions*, J. Analyse Math. **75** (1998), §4 (pp. 255–256).  
**Notebook items addressed:**
- **N-10** (closedness of $\Lambda$ in $W(\Gamma, \varphi)$ and diagonal compactness of $W(\Gamma, \varphi)$);
- **N-11** (Lemma 3 fixes: $\varepsilon^p$ instead of $\varepsilon$ on the corona integral, $h|_{\beta'}$ instead of $h|_\beta$, adjoint reversal for $p = \infty$ bypassed via `BD.isSampling_top_iff_zero`, and no corona splitting needed for $p = \infty$);
- **N-12** (complete proof of Theorem 3, including Beurling's Montel argument for the $\Leftarrow$ direction and reduction to a separated subsequence via Proposition 2 for $\Rightarrow$).

---

## 1. Dependencies

| Source | Exact Lean declaration(s) | Role in M06 |
|---|---|---|
| **M00 (`BeurlingDensity.Defs`)** | `BD.IsBoundedLapWeight`, `BD.IsWeakDbarSol`, `BD.fockNorm`, `BD.MemFock`, `BD.MemFockZero`, `BD.seqNorm`, `BD.IsSampling`, `BD.IsSamplingZero`, `BD.IsUniquenessSet`, `BD.IsSeparated`, `BD.phiTrans`, `BD.frechetDist`, `BD.TendstoCompactwise`, `BD.WeakLimitSet` | Definitions of Fréchet distance, compactwise convergence, hull $W(\Gamma, \varphi)$, sampling, uniqueness sets |
| **M02 (`BeurlingDensity.LocalEstimates`)** | `BD.exists_local_pointwise_bound`, `BD.plancherel_polya`, `BD.exists_subseq_tendstoLocallyUniformly_fock` | Uniform-in-$j$ local Plancherel–Pólya bound in Lemma 3 ($p < \infty$), upper sampling bound for $\Lambda$, Montel compactness in Theorem 3 |
| **M03 (`BeurlingDensity.BergmanAndDbar`)** | `BD.theoremA`, `BD.isSampling_top_iff_zero` | Uniform-in-$j$ weighted $L^p$ $\bar{\partial}$-estimate in Lemma 3 ($1 \le p \le \infty$); reduction of $\mathcal{F}^\infty_\psi$-sampling to $\mathcal{F}^{\infty,0}_\psi$-sampling |
| **M04 (`BeurlingDensity.BasicNecessary`)** | `BD.prop2` | Extracting a uniformly separated sampling subsequence $\Gamma' \subseteq \Gamma$ in Theorem 3 ($\Rightarrow$) |
| **M05 (`BeurlingDensity.Translations`)** | `BD.phiTrans_isBoundedLapWeight`, `BD.phiTrans_growth`, `BD.phiTrans_equicontinuous`, `BD.exists_translation_holo`, `BD.translation_isometry`, `BD.isSampling_translate_iff`, `BD.exists_subseq_phiTrans_tendsto`, `BD.exists_isBoundedLapWeight_of_tendstoLocallyUniformly` | Translation invariance of sampling with the exact same constant $C$, normal-family compactness of $\{\varphi_{a_j}\}$, stability of `IsBoundedLapWeight` |
| **`BOC` (`BerndtssonOrtegaCerda.*`)** | `BOC.card_le_floor_of_sep`, `BOC.ncard_inter_ball_le_of_sep`, `BOC.tsum_lintegral_ball_le_of_card_le`, `BOC.weyl_dbar` | Uniform-in-$j$ bounded overlap of unit balls around $\delta_0$-separated sets; replacing weak holomorphic solutions by entire functions |
| **Mathlib** | `Metric.infEDist`, `frontier`, `IsCompact`, `ContDiffBump`, `TopologicalSpace.SecondCountableTopology`, `ArzelaAscoli`, `TendstoLocallyUniformly`, `MeasureTheory.eLpNorm_add_le` | Hausdorff/Fréchet distance estimates, countable basis of $\mathbb{C}$, smooth cutoffs, Minkowski inequality |

---

## 2. Beurling Compactwise Convergence and Compactness

Recall from `BeurlingDensity/Defs.lean`:
$$
[Q, R] := \mathrm{frechetDist}\,Q\,R = \max\!\left(\sup_{z \in Q}\mathrm{infEDist}(z, R),\;\sup_{z \in R}\mathrm{infEDist}(z, Q)\right) \in [0, \infty],
$$
and $Q_j \rightharpoonup Q$ (`TendstoCompactwise Qs Q`) means that for every compact set $D \subseteq \mathbb{C}$,
$$
[(Q_j \cap D) \cup \partial D,\; (Q \cap D) \cup \partial D] \longrightarrow 0 \qquad (j \to \infty).
$$

**Auxiliary lemma (Triangle inequality for `frechetDist`).** For any $A, B, C \subseteq \mathbb{C}$,
$$
[A, C] \le [A, B] + [B, C].
$$
*Proof.* Fix $x \in A$. For every $y \in B$, $\mathrm{infEDist}(x, C) \le \mathrm{edist}(x, y) + \mathrm{infEDist}(y, C) \le \mathrm{edist}(x, y) + \sup_{y' \in B}\mathrm{infEDist}(y', C)$. Taking the infimum over $y \in B$ yields $\mathrm{infEDist}(x, C) \le \mathrm{infEDist}(x, B) + [B, C] \le [A, B] + [B, C]$. Taking the supremum over $x \in A$, and applying the symmetric argument with $A$ and $C$ swapped, yields $[A, C] \le [A, B] + [B, C]$. $\square$

### 2.1. Equivalence with the Sequential Fell / Chabauty Criterion

#### Theorem (`BD.tendstoCompactwise_iff_fell`)

```lean
/-- Equivalence between Beurling's compactwise convergence `Q_j ⇀ Q` (for closed `Q`) and the
sequential Fell/Chabauty criterion: every point of `Q` is a limit of points in `Q_j`, and every
cluster point of a sequence in `Q_j` lies in `Q`. -/
theorem tendstoCompactwise_iff_fell {Qs : ℕ → Set ℂ} {Q : Set ℂ} (hQ : IsClosed Q) :
    TendstoCompactwise Qs Q ↔
      (∀ z ∈ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist z w < ε) ∧
      (∀ (σ : ℕ → ℕ) (w : ℕ → ℂ) (z : ℂ), StrictMono σ → (∀ j, w j ∈ Qs (σ j)) →
        Tendsto w atTop (𝓝 z) → z ∈ Q) := sorry
```

#### Detailed Proof

Let us denote the two Fell conditions on the right-hand side by **(F1)** (lower semicontinuity: every $z \in Q$ is eventually within $\varepsilon$ of $Q_j$) and **(F2)** (upper semicontinuity: every limit of a subsequence $w_j \in Q_{\sigma(j)}$ belongs to $Q$).

**Direction ($\Rightarrow$):** Assume `TendstoCompactwise Qs Q`.

- *Proof of (F1):* Let $z \in Q$ and $\varepsilon > 0$. Take the compact disc $D := \overline{B}(z, \varepsilon)$, whose topological frontier in $\mathbb{C}$ is the circle $\partial D = S(z, \varepsilon) = \{w : |w - z| = \varepsilon\}$. By `TendstoCompactwise Qs Q`, eventually in $j$:
  $$
  [(Q_j \cap D) \cup \partial D,\; (Q \cap D) \cup \partial D] < \mathrm{ofReal}(\varepsilon).
  $$
  Since $z \in Q \cap D \subseteq (Q \cap D) \cup \partial D$, this gives $\mathrm{infEDist}(z, (Q_j \cap D) \cup \partial D) < \mathrm{ofReal}(\varepsilon)$. Therefore there exists $w \in (Q_j \cap D) \cup \partial D$ with $|z - w| < \varepsilon$. Every point of $\partial D = S(z, \varepsilon)$ has distance $\varepsilon$ from $z$, so $w \notin \partial D$. Hence $w \in Q_j \cap D \subseteq Q_j$ with $|z - w| < \varepsilon$.

- *Proof of (F2):* Let $\sigma : \mathbb{N} \to \mathbb{N}$ be strictly monotone, $w_j \in Q_{\sigma(j)}$, and $w_j \to z$. Since $Q$ is closed (`hQ`), to prove $z \in Q$ it suffices to show that for every $\varepsilon > 0$ there exists $q \in Q$ with $|z - q| < \varepsilon$ (which proves $z \in \overline{Q} = Q$, handling $Q = \emptyset$ automatically by producing a contradiction).

  Fix $\varepsilon > 0$ and take $D := \overline{B}(z, \varepsilon)$ (again $\partial D = S(z, \varepsilon)$). Since $w_j \to z$, choose $J_1$ such that $|w_j - z| < \varepsilon/2$ for all $j \ge J_1$; in particular $w_j \in Q_{\sigma(j)} \cap D$. Since $\sigma(j) \to \infty$ and `TendstoCompactwise Qs Q` holds on $D$, choose $J_2$ such that for all $j \ge J_2$,
  $$
  [(Q_{\sigma(j)} \cap D) \cup \partial D,\; (Q \cap D) \cup \partial D] < \mathrm{ofReal}(\varepsilon/2).
  $$
  Take $j := \max(J_1, J_2)$. Because $w_j \in (Q_{\sigma(j)} \cap D) \cup \partial D$, we find $q \in (Q \cap D) \cup \partial D$ with $|w_j - q| < \varepsilon/2$. By the triangle inequality,
  $$
  |z - q| \le |z - w_j| + |w_j - q| < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon.
  $$
  Hence $q \notin \partial D = S(z, \varepsilon)$, so $q \in Q \cap D \subseteq Q$ and $|z - q| < \varepsilon$, as required.

**Direction ($\Leftarrow$):** Assume **(F1)** and **(F2)**. Let $D \subseteq \mathbb{C}$ be compact and let $\varepsilon > 0$. Set $A_j := (Q_j \cap D) \cup \partial D$ and $A := (Q \cap D) \cup \partial D$. We show that eventually $[A_j, A] \le \mathrm{ofReal}(\varepsilon)$.

- *Part (a): Eventually $\sup_{z \in A} \mathrm{infEDist}(z, A_j) \le \mathrm{ofReal}(\varepsilon)$.*  
  Because $D$ is compact in the Hausdorff space $\mathbb{C}$, $D$ is closed, so $\partial D \subseteq D$ is closed and hence compact; similarly $Q \cap D$ is a closed subset of $D$, hence compact. Therefore $A = (Q \cap D) \cup \partial D$ is compact. Cover $A$ by finitely many open balls $B(x_1, \varepsilon/2), \dots, B(x_N, \varepsilon/2)$ with centers $x_1, \dots, x_N \in A$. For each $k \in \{1, \dots, N\}$:
  - If $x_k \in \partial D$: then $x_k \in A_j$ for all $j$, so $\mathrm{infEDist}(x_k, A_j) = 0 < \mathrm{ofReal}(\varepsilon/2)$.
  - If $x_k \in (Q \cap D) \setminus \partial D$: since $D$ is closed, $D \setminus \partial D = \operatorname{int}(D)$, so there exists $r_k \in (0, \varepsilon/2]$ with $B(x_k, r_k) \subseteq D$. Applying **(F1)** to $x_k \in Q$ and $r_k > 0$, eventually there exists $w \in Q_j$ with $|x_k - w| < r_k$. Then $w \in Q_j \cap B(x_k, r_k) \subseteq Q_j \cap D \subseteq A_j$, so $\mathrm{infEDist}(x_k, A_j) < \mathrm{ofReal}(r_k) \le \mathrm{ofReal}(\varepsilon/2)$.

  Taking the finite intersection over $k = 1, \dots, N$, eventually $\mathrm{infEDist}(x_k, A_j) < \mathrm{ofReal}(\varepsilon/2)$ for every $k$. Then for any $z \in A$, choosing $k$ with $|z - x_k| < \varepsilon/2$ yields
  $$
  \mathrm{infEDist}(z, A_j) \le \mathrm{edist}(z, x_k) + \mathrm{infEDist}(x_k, A_j) < \mathrm{ofReal}(\varepsilon/2) + \mathrm{ofReal}(\varepsilon/2) = \mathrm{ofReal}(\varepsilon).
  $$
  Taking $\sup_{z \in A}$ gives $\sup_{z \in A}\mathrm{infEDist}(z, A_j) \le \mathrm{ofReal}(\varepsilon)$.

- *Part (b): Eventually $\sup_{w \in A_j} \mathrm{infEDist}(w, A) \le \mathrm{ofReal}(\varepsilon)$.*  
  Suppose for contradiction that for infinitely many $j$ we have $\sup_{w \in A_j} \mathrm{infEDist}(w, A) > \mathrm{ofReal}(\varepsilon)$. Then there exist a strictly monotone $\sigma : \mathbb{N} \to \mathbb{N}$ and points $w_j \in A_{\sigma(j)}$ with $\mathrm{infEDist}(w_j, A) > \mathrm{ofReal}(\varepsilon)$ for all $j$. Since $\partial D \subseteq A$ would give $\mathrm{infEDist}(w_j, A) = 0$, necessarily $w_j \in Q_{\sigma(j)} \cap D$ for all $j$. By compactness of $D$, extract a strictly monotone subsequence $\tau : \mathbb{N} \to \mathbb{N}$ such that $w_{\tau(j)} \to z$ for some $z \in D$. Since $\sigma \circ \tau$ is strictly monotone and $w_{\tau(j)} \in Q_{\sigma(\tau(j))}$, condition **(F2)** gives $z \in Q$. Hence $z \in Q \cap D \subseteq A$, so
  $$
  \mathrm{infEDist}(w_{\tau(j)}, A) \le \mathrm{edist}(w_{\tau(j)}, z) \longrightarrow 0,
  $$
  contradicting $\mathrm{infEDist}(w_{\tau(j)}, A) > \mathrm{ofReal}(\varepsilon)$ for all $j$.

Combining Parts (a) and (b), $[A_j, A] \le \mathrm{ofReal}(\varepsilon)$ eventually for every $\varepsilon > 0$, i.e., $[A_j, A] \to 0$. $\blacksquare$

---

### 2.2. Diagonal Compactness of Closed Sets and Preservation of Separation

#### Theorem (`BD.exists_subseq_tendstoCompactwise`)

```lean
/-- Sequential compactness of closed subsets of `ℂ` under Beurling compactwise convergence. -/
theorem exists_subseq_tendstoCompactwise (Qs : ℕ → Set ℂ) :
    ∃ (σ : ℕ → ℕ) (Q : Set ℂ), StrictMono σ ∧ IsClosed Q ∧
      TendstoCompactwise (fun j ↦ Qs (σ j)) Q := sorry
```

#### Detailed Proof

Since $\mathbb{C}$ is second-countable, fix a countable basis $\{U_n\}_{n \in \mathbb{N}}$ of open subsets of $\mathbb{C}$ (e.g., all open balls $B(q, r)$ with $q \in \mathbb{Q} + i\mathbb{Q}$ and $r \in \mathbb{Q}_{>0}$).

Construct recursively strictly monotone sequences $\sigma_n : \mathbb{N} \to \mathbb{N}$ as follows: set $\sigma_0 := \mathrm{id}$. Given $\sigma_n$, consider the truth values $P_n(j) := (Q_{\sigma_n(j)} \cap U_n).\mathrm{Nonempty}$:
- If $P_n(j)$ holds for infinitely many $j$, choose a strictly monotone $\tau_{n+1} : \mathbb{N} \to \mathbb{N}$ such that $(Q_{(\sigma_n \circ \tau_{n+1})(j)} \cap U_n).\mathrm{Nonempty}$ for **all** $j \in \mathbb{N}$, and label $U_n$ as *hit*.
- Otherwise, there exists $J_n$ such that $Q_{\sigma_n(j)} \cap U_n = \emptyset$ for all $j \ge J_n$; set $\tau_{n+1}(j) := j + J_n$, so $Q_{(\sigma_n \circ \tau_{n+1})(j)} \cap U_n = \emptyset$ for **all** $j \in \mathbb{N}$, and label $U_n$ as *missed*.

Put $\sigma_{n+1} := \sigma_n \circ \tau_{n+1}$, and define the Cantor diagonal subsequence $\sigma(k) := \sigma_{k+1}(k)$ (`StrictMono σ`, since $\tau_{k+2}(k+1) \ge k+1 > k$ implies $\sigma(k+1) = \sigma_{k+1}(\tau_{k+2}(k+1)) > \sigma_{k+1}(k) = \sigma(k)$). For every $n \in \mathbb{N}$, the tail $\{\sigma(k) : k \ge n\}$ is a subsequence of $\sigma_{n+1}$, so:
- if $U_n$ is *hit*, then $(Q_{\sigma(k)} \cap U_n).\mathrm{Nonempty}$ for all $k \ge n$;
- if $U_n$ is *missed*, then $Q_{\sigma(k)} \cap U_n = \emptyset$ for all $k \ge n$.

Define
$$
Q := \left(\bigcup_{U_n\text{ missed}} U_n\right)^c.
$$
1. *Closedness:* $Q$ is the complement of a union of open sets, hence `IsClosed Q`.
2. *Condition (F1):* Let $z \in Q$ and $\varepsilon > 0$. Since $\{U_n\}$ is a basis, pick $n$ with $z \in U_n \subseteq B(z, \varepsilon)$. Since $z \in Q$, $U_n$ is not missed, hence $U_n$ is hit. Therefore for all $k \ge n$ there exists $w \in Q_{\sigma(k)} \cap U_n \subseteq Q_{\sigma(k)} \cap B(z, \varepsilon)$, i.e., $|z - w| < \varepsilon$.
3. *Condition (F2):* Suppose $\rho : \mathbb{N} \to \mathbb{N}$ is strictly monotone, $w_j \in Q_{\sigma(\rho(j))}$, and $w_j \to z$. If $z \notin Q$, then $z \in U_n$ for some missed $U_n$. Since $U_n$ is open and $w_j \to z$, and $\rho(j) \to \infty$, there exists $j$ with $\rho(j) \ge n$ and $w_j \in U_n$, contradicting $Q_{\sigma(\rho(j))} \cap U_n = \emptyset$. Thus $z \in Q$.

By `tendstoCompactwise_iff_fell`, `TendstoCompactwise (fun j ↦ Qs (σ j)) Q`. $\blacksquare$

#### Theorem (`BD.isSeparated_of_tendstoCompactwise`)

```lean
/-- A compactwise limit of uniformly `δ`-separated sets is uniformly `δ`-separated. -/
theorem isSeparated_of_tendstoCompactwise {Qs : ℕ → Set ℂ} {Q : Set ℂ} (hQ : IsClosed Q)
    (hconv : TendstoCompactwise Qs Q) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j, ∀ a ∈ Qs j, ∀ b ∈ Qs j, a ≠ b → δ ≤ dist a b) :
    ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → δ ≤ dist a b := sorry
```

#### Detailed Proof

Let $a, b \in Q$ with $a \ne b$, and take any $0 < \varepsilon < |a - b|/2$. By `tendstoCompactwise_iff_fell hQ` (Condition (F1)) applied to both $a$ and $b$, there exists $j \in \mathbb{N}$ and points $a_j, b_j \in Q_j$ with $|a - a_j| < \varepsilon$ and $|b - b_j| < \varepsilon$. By the triangle inequality,
$$
|a_j - b_j| \ge |a - b| - |a - a_j| - |b - b_j| > |a - b| - 2\varepsilon > 0,
$$
so $a_j \ne b_j$. By $\delta$-separation of $Q_j$,
$$
\delta \le |a_j - b_j| \le |a - b| + |a - a_j| + |b - b_j| < |a - b| + 2\varepsilon.
$$
Since $\varepsilon \in (0, |a - b|/2)$ was arbitrary, letting $\varepsilon \downarrow 0$ yields $\delta \le |a - b|$. $\blacksquare$

---

### 2.3. Compactness of the Hull $W(\Gamma, \varphi)$

#### Theorem (`BD.weakLimitSet_compact`)

```lean
/-- Compactness of `W(Γ, φ)` (p. 255): every sequence `((Γ_j, φ_j))` in `WeakLimitSet μ Γ` has a
subsequence converging compactwise to an element of `WeakLimitSet μ Γ`. -/
theorem weakLimitSet_compact {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (Γ : Set ℂ)
    (ps : ℕ → Set ℂ × (ℂ → ℝ)) (hps : ∀ j, ps j ∈ WeakLimitSet μ Γ) :
    ∃ (σ : ℕ → ℕ) (Λ : Set ℂ) (ψ : ℂ → ℝ), StrictMono σ ∧ (Λ, ψ) ∈ WeakLimitSet μ Γ ∧
      TendstoCompactwise (fun j ↦ (ps (σ j)).1) Λ ∧
      TendstoLocallyUniformly (fun j ↦ (ps (σ j)).2) ψ atTop := sorry
```

#### Detailed Proof

Write $p_j = (\Lambda_j, \psi_j) \in W(\Gamma, \varphi)$. For each $j$, by definition of `WeakLimitSet μ Γ`, $\Lambda_j$ is closed and there exists a sequence $a^{(j)} : \mathbb{N} \to \mathbb{C}$ such that $(\Gamma - a^{(j)}_n) \rightharpoonup \Lambda_j$ and $\varphi_{a^{(j)}_n} \to \psi_j$ locally uniformly as $n \to \infty$.

**Step 1: Extracting a convergent subsequence $(\Lambda_{\sigma(j)}, \psi_{\sigma(j)}) \to (\Lambda, \psi)$.**  
1. Apply `exists_subseq_tendstoCompactwise` to $j \mapsto \Lambda_j$ to obtain a strictly monotone $\sigma_1 : \mathbb{N} \to \mathbb{N}$ and a closed set $\Lambda \subseteq \mathbb{C}$ such that $\Lambda_{\sigma_1(j)} \rightharpoonup \Lambda$.
2. The growth bound `phiTrans_growth hφ` and local Lipschitz bound `phiTrans_equicontinuous hφ` hold uniformly for all $\varphi_{a^{(j)}_n}$. Passing to the pointwise limit $n \to \infty$, the exact same uniform bounds hold for every $\psi_j$:
   - $|\psi_j(z)| \le C M(1 + |z|^2 \log(\max(1, |z|)))$ for all $j \in \mathbb{N}, z \in \mathbb{C}$;
   - $|\psi_j(z) - \psi_j(w)| \le L_R |z - w|$ for all $j \in \mathbb{N}$ and $z, w \in \overline{B}(0, R)$.

   By the same Arzelà–Ascoli + Cantor diagonal argument on $K_N = \overline{B}(0, N)$ as in M05 §8.2, extract a strictly monotone $\sigma_2 : \mathbb{N} \to \mathbb{N}$ and a continuous function $\psi : \mathbb{C} \to \mathbb{R}$ such that, setting $\sigma := \sigma_1 \circ \sigma_2$, we have $\psi_{\sigma(j)} \to \psi$ locally uniformly on $\mathbb{C}$ (and $\Lambda_{\sigma(j)} \rightharpoonup \Lambda$ still holds since $\sigma$ is a subsequence of $\sigma_1$).

**Step 2: Diagonal sequence witnessing $(\Lambda, \psi) \in W(\Gamma, \varphi)$.**  
For each $m \ge 1$, set $D_m := \overline{B}(0, m)$ (compact, with $\partial D_m = S(0, m)$). For each $k \ge 1$:
1. Since $\Lambda_{\sigma(j)} \rightharpoonup \Lambda$ on each $D_1, \dots, D_k$ and $\psi_{\sigma(j)} \to \psi$ uniformly on $D_k$, choose $j_k \in \mathbb{N}$ such that
   - for all $m \in \{1, \dots, k\}$, $[(\Lambda_{\sigma(j_k)} \cap D_m) \cup \partial D_m,\; (\Lambda \cap D_m) \cup \partial D_m] < \mathrm{ofReal}\!\left(\frac{1}{2k}\right)$;
   - for all $z \in D_k$, $|\psi_{\sigma(j_k)}(z) - \psi(z)| < \frac{1}{2k}$.
2. Because $(\Lambda_{\sigma(j_k)}, \psi_{\sigma(j_k)}) \in W(\Gamma, \varphi)$ is approximated by $(\Gamma - a^{(\sigma(j_k))}_n, \varphi_{a^{(\sigma(j_k))}_n})$, choose $n_k \in \mathbb{N}$ and set $b_k := a^{(\sigma(j_k))}_{n_k} \in \mathbb{C}$ such that
   - for all $m \in \{1, \dots, k\}$, $[((\Gamma - b_k) \cap D_m) \cup \partial D_m,\; (\Lambda_{\sigma(j_k)} \cap D_m) \cup \partial D_m] < \mathrm{ofReal}\!\left(\frac{1}{2k}\right)$;
   - for all $z \in D_k$, $|\varphi_{b_k}(z) - \psi_{\sigma(j_k)}(z)| < \frac{1}{2k}$.

By the triangle inequality for `frechetDist` and $|\cdot|$, for every $k \ge 1$:
- for all $m \in \{1, \dots, k\}$, $[((\Gamma - b_k) \cap D_m) \cup \partial D_m,\; (\Lambda \cap D_m) \cup \partial D_m] < \mathrm{ofReal}(1/k)$;
- for all $z \in D_k$, $|\varphi_{b_k}(z) - \psi(z)| < 1/k$.

Setting $b_0 := b_1$, we check that $b : \mathbb{N} \to \mathbb{C}$ witnesses $(\Lambda, \psi) \in W(\Gamma, \varphi)$:
1. *Locally uniform convergence $\varphi_{b_k} \to \psi$:* On every compact set $K \subseteq \mathbb{C}$, choose $m$ with $K \subseteq D_m$; then $\sup_{z \in K} |\varphi_{b_k}(z) - \psi(z)| < 1/k$ for all $k \ge m$.
2. *Compactwise convergence $(\Gamma - b_k) \rightharpoonup \Lambda$:* We verify the two Fell conditions of `tendstoCompactwise_iff_fell` (using `IsClosed Λ`):
   - *(F1):* Let $z \in \Lambda$ and $\varepsilon > 0$. Pick an integer $m > |z| + \varepsilon$, so $z \in \Lambda \cap D_m$ and $\operatorname{dist}(z, \partial D_m) = m - |z| > \varepsilon$. For all $k \ge m$ with $1/k < \varepsilon$, there exists $w \in ((\Gamma - b_k) \cap D_m) \cup \partial D_m$ with $|z - w| < 1/k < \varepsilon$; since $\operatorname{dist}(z, \partial D_m) > \varepsilon$, $w \notin \partial D_m$, so $w \in \Gamma - b_k$.
   - *(F2):* Suppose $\rho$ is strictly monotone, $w_j \in \Gamma - b_{\rho(j)}$, and $w_j \to z$. Pick an integer $m > |z| + 1$. For any $0 < \varepsilon < 1/2$, choose $j$ large enough that $|w_j - z| < \varepsilon$ (so $|w_j| < m - 1/2$, hence $w_j \in D_m$ and $\operatorname{dist}(w_j, \partial D_m) \ge 1/2 > \varepsilon$) and $\rho(j) \ge m$ with $1/\rho(j) < \varepsilon$. Then there exists $q \in (\Lambda \cap D_m) \cup \partial D_m$ with $|w_j - q| < \varepsilon$; since $\operatorname{dist}(w_j, \partial D_m) \ge 1/2 > \varepsilon$, necessarily $q \in \Lambda$, and $|z - q| < 2\varepsilon$. Since $\varepsilon \in (0, 1/2)$ is arbitrary and $\Lambda$ is closed, $z \in \Lambda$.

Hence $(\Lambda, \psi) \in W(\Gamma, \varphi)$, completing the proof. $\blacksquare$

---

## 3. Lemma 3 — Stability of Sampling Under Compactwise Limits

#### Theorem (`BD.lemma3`)

```lean
/-- **Lemma 3 (pp. 255–256):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`) and `(Λ, ψ) ∈ W(Γ, φ)`, then `Λ` is a sampling sequence for `𝓕^p_ψ`. -/
theorem lemma3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ)
    {Λ : Set ℂ} {ψ : ℂ → ℝ} (hW : (Λ, ψ) ∈ WeakLimitSet μ Γ) :
    IsSampling ψ p Λ := sorry
```

#### Detailed Proof

**Common setup.**  
From `hW : (Λ, ψ) ∈ WeakLimitSet μ Γ`, we have `hΛ : IsClosed Λ` and a sequence $a : \mathbb{N} \to \mathbb{C}$ such that, setting $\Gamma_j := \Gamma - a_j$ and $\varphi_j := \mathrm{phiTrans}\,\mu\,(a_j)$, we have $\Gamma_j \rightharpoonup \Lambda$ and $\varphi_j \to \psi$ locally uniformly.
- By `phiTrans_isBoundedLapWeight hφ`, each $(\varphi_j, \mu_{a_j})$ satisfies `IsBoundedLapWeight φ_j μ_{a_j} m M`.
- By `exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ`, there exists $\nu$ such that `IsBoundedLapWeight ψ ν m M`.
- Let $\delta_0 > 0$ be the separation constant of $\Gamma$ (`hsep`). Then every translate $\Gamma_j$ is $\delta_0$-separated, and by `isSeparated_of_tendstoCompactwise hΛ`, $\Lambda$ is also $\delta_0$-separated (`IsSeparated Λ`).
- From `hS : IsSampling φ p Γ`, pick $C_0 > 0$ such that for all $f \in \mathcal{F}^p_\varphi$, $(p \ne \infty \to C_0^{-1}\|f|\Gamma\|_{\varphi, p} \le \|f\|_{\varphi, p})$ and $\|f\|_{\varphi, p} \le C_0 \|f|\Gamma\|_{\varphi, p}$. By `isSampling_translate_iff hφ (a j) p Γ C_0`, for **every** $j \in \mathbb{N}$ and every $g \in \mathcal{F}^p_{\varphi_j}$,
  $$
  \|g\|_{\varphi_j, p} \le C_0\,\|g|\Gamma_j\|_{\varphi_j, p}.
  $$
- By `theoremA m M hφ.hm hφ.hmM`, there is a constant $C_A \ge 0$ depending **only on $m$ and $M$** (hence uniform in $j$ and $p$) such that for every $j \in \mathbb{N}$, every $1 \le p \le \infty$, and every measurable $F$ with $\|F e^{-\varphi_j}\|_p < \infty$, there exists a weak solution $u$ of $\bar{\partial} u = F$ on $\mathbb{C}$ satisfying $\|u e^{-\varphi_j}\|_p \le C_A\,\|F e^{-\varphi_j}\|_p$. Set $C_A' := \max(C_A, 1) > 0$ so that $C_A'$ is strictly positive while preserving $\|u e^{-\varphi_j}\|_p \le C_A'\,\|F e^{-\varphi_j}\|_p$.
- For any radius $R > 2$, define the smooth radial cutoff $\chi_R(z) := \mathrm{BOC.cutProfile}((R - 1)^2, R^2, \|z\|^2) \in C^\infty_c(\mathbb{C}, [0, 1])$ (from `BerndtssonOrtegaCerda.Potential.Radial`, avoiding non-smoothness of $|z|$ at $0$). Then:
  - $\chi_R(z) = 1$ for $|z| \le R - 1$, and $\chi_R(z) = 0$ for $|z| \ge R$;
  - $\operatorname{supp}(\bar{\partial}\chi_R) \subseteq \{z : R - 1 \le |z| \le R\}$;
  - by `BOC.dbar_cplx_comp_normSq`, $|\bar{\partial}\chi_R(z)| \le C_0 \cdot R / (2R - 1) \le C_0$ everywhere on $\mathbb{C}$ for $R \ge 1$, so setting $C_\chi := \max(C_0, 1) > 0$ gives a strictly positive bound independent of $R$.

We split into the two cases $1 \le p < \infty$ and $p = \infty$. *(Note: Case 2 never uses `hsep : IsSeparated Γ`, though `hsep` is genuinely needed in Case 1.)*

---

### Case 1: $1 \le p < \infty$ (fixing the $\varepsilon^p$ and $h|_{\beta'}$ errors of NOTEBOOK N-11)

Let $p_0 := p.\mathrm{toReal} \in [1, \infty)$. Since $\Lambda$ is uniformly separated (hence `IsFiniteUnionSeparated Λ`), `plancherel_polya` applied to $(\psi, \nu)$ immediately provides $C_{\mathrm{PP}} > 0$ such that $\|f|\Lambda\|_{\psi, p} \le C_{\mathrm{PP}}\|f\|_{\psi, p}$ for all $f \in \mathcal{F}^p_\psi$. Thus it suffices to establish a uniform lower bound: there exists $\varepsilon_0 > 0$ (depending only on $C_0, C_A', C_\chi, \delta_0, M, p$) such that
$$
\forall\, f \in \mathcal{F}^p_\psi,\quad \|f\|_{\psi, p} = 1 \implies \|f|\Lambda\|_{\psi, p} \ge \varepsilon_0.
$$
(By homogeneity, this yields $\|f\|_{\psi, p} \le \varepsilon_0^{-1}\|f|\Lambda\|_{\psi, p}$ for all $f \in \mathcal{F}^p_\psi$, and taking $C := \max(C_{\mathrm{PP}}, \varepsilon_0^{-1}) > 0$ gives `IsSampling ψ p Λ`.)

**Uniform-in-$j$ local Plancherel–Pólya inequality.**  
Apply `BD.plancherel_polya_local M hM δ₀ hδ₀ p hp hp'` directly (whose constant $C_{\mathrm{loc}} \ge 0$ depends **only on $M, \delta_0, p$** and quantifies $\varphi, \mu, m, B, F$ inside $\exists C$; replace $C_{\mathrm{loc}}$ by $\max(C_{\mathrm{loc}}, 1)$ if needed). For every $j \in \mathbb{N}$ and every subset $B \subseteq \Gamma_j$ (which is $\delta_0$-separated), writing $U_B := \bigcup_{\gamma \in B} B(\gamma, 1)$:
$$
\|F|B\|_{\varphi_j, p} \le C_{\mathrm{loc}}\,\|F e^{-\varphi_j}\|_{L^p(U_B)}
\qquad \text{whenever $F$ is holomorphic on } U_B.
\tag{$\star$}
$$

**Proof of the lower bound $\|f|\Lambda\|_{\psi, p} \ge \varepsilon_0$.**  
Choose the explicit threshold (using $C_A' \ge 1$ and $C_\chi \ge 1$ so no denominator can vanish):
$$
\varepsilon_0 := \min\!\left(\frac{1}{4},\; \frac{1}{16 C_A' C_\chi},\; \frac{1}{4 C_0\bigl(4 + C_{\mathrm{loc}}(2 + 6 C_A' C_\chi)\bigr)}\right) > 0,
$$
and suppose for contradiction that there exists $f \in \mathcal{F}^p_\psi$ with $\|f\|_{\psi, p} = 1$ and $\|f|\Lambda\|_{\psi, p} < \varepsilon_0$. Write $\varepsilon := \varepsilon_0$.

1. *Cutoff radius $R$:* Since $\int_{\mathbb{C}} |f|^{p_0} e^{-p_0 \psi}\,d\sigma = 1 < \infty$, by monotone convergence choose $R > 4$ large enough that
   $$
   \int_{|z| \ge R - 3} |f(z)|^{p_0} e^{-p_0 \psi(z)}\,d\sigma(z) < \varepsilon^{p_0}
   \qquad \text{(note the exponent $\varepsilon^{p_0}$, fixing NOTEBOOK N-11)}.
   $$
   In particular, since $\varepsilon \le 1/4$ and $p_0 \ge 1$,
   $$
   \|f e^{-\psi}\|_{L^p(B(0, R - 1))} \ge (1 - \varepsilon^{p_0})^{1/p_0} \ge 1 - \varepsilon \ge \frac{3}{4}.
   $$
   Let $\chi := \chi_R$ be the smooth cutoff defined above, and set $h := \chi f$.

2. *Choice of $j$ sufficiently large:* Fix $\eta > 0$ such that $e^\eta \le 8/7$ (so $e^{-\eta} \ge 7/8$ and $e^\eta \le 2$). Let $D' := \overline{B}(0, R - 1)$ and $N_R := \lfloor (2(R - 1)/\delta_0 + 1)^2 \rfloor$; by `BOC.ncard_inter_ball_le_of_sep`, every $\delta_0$-separated set has at most $N_R$ points in the open disc $B(0, R - 1)$ (which contains $\beta_1 = \Gamma_j \cap \overline{B}(0, R - 2)$ since $R > 4$). Because $z \mapsto |f(z)| e^{-\psi(z)}$ is continuous on the compact disc $D'$, hence uniformly continuous on $D'$, choose $\rho \in (0, \min(\delta_0/3, 1/2))$ such that
   $$
   z, w \in D',\;|z - w| < \rho \implies \bigl||f(z)| e^{-\psi(z)} - |f(w)| e^{-\psi(w)}\bigr| \le \frac{\varepsilon}{N_R + 1}.
   $$
   Since $\varphi_j \to \psi$ uniformly on $\overline{B}(0, R + 3)$ and $\Gamma_j \rightharpoonup \Lambda$ on $D'$, choose $j \in \mathbb{N}$ such that:
   - $|\varphi_j(z) - \psi(z)| \le \eta$ for all $z \in \overline{B}(0, R + 3)$;
   - $[(\Gamma_j \cap D') \cup \partial D',\; (\Lambda \cap D') \cup \partial D'] < \mathrm{ofReal}(\rho)$.

3. *Solving $\bar{\partial} u = f\,\bar{\partial}\chi$ and constructing the entire approximant $g = h - u$:*  
   The $(0, 1)$-datum $F := f\,\bar{\partial}\chi$ is smooth and supported in $\{R - 1 \le |z| \le R\} \subseteq \overline{B}(0, R + 3)$, with
   $$
   \|F e^{-\varphi_j}\|_p
   \le C_\chi\, e^\eta \left(\int_{R - 1 \le |z| \le R} |f(z)|^{p_0} e^{-p_0 \psi(z)}\,d\sigma(z)\right)^{1/p_0}
   \le 2 C_\chi \varepsilon.
   $$
   By `theoremA` for the weight $\varphi_j$, there exists a weak solution $u$ of $\bar{\partial} u = F$ on $\mathbb{C}$ with
   $$
   \|u e^{-\varphi_j}\|_p \le C_A'\,\|F e^{-\varphi_j}\|_p \le 2 C_A' C_\chi \varepsilon.
   $$
   Since $f$ is entire, $\bar{\partial} h = \bar{\partial}(\chi f) = f\,\bar{\partial}\chi = F$, so $h - u$ solves $\bar{\partial}(h - u) = 0$ weakly on $\mathbb{C}$. By `BOC.weyl_dbar`, $h - u$ agrees almost everywhere with an entire function $g : \mathbb{C} \to \mathbb{C}$. Redefine $\tilde{u} := h - g$; then $\tilde{u} = u$ a.e., so $\|\tilde{u} e^{-\varphi_j}\|_p \le 2 C_A' C_\chi \varepsilon$, and now $g = h - \tilde{u}$ holds **pointwise everywhere** on $\mathbb{C}$. In particular:
   - on $B(0, R - 1)$, $h = f$ is holomorphic, so $\tilde{u} = f - g$ is **holomorphic on $B(0, R - 1)$**;
   - on $\{|z| > R\}$, $h = 0$, so $g = -\tilde{u}$ is **holomorphic on $\{|z| > R\}$**.

4. *Membership $g \in \mathcal{F}^p_{\varphi_j}$ and lower bound $\|g\|_{\varphi_j, p} \ge 1/2$:*  
   Since $h$ has compact support in $\overline{B}(0, R)$ and $\tilde{u} e^{-\varphi_j} \in L^p$, Minkowski's inequality yields $\|g\|_{\varphi_j, p} \le \|h e^{-\varphi_j}\|_p + \|\tilde{u} e^{-\varphi_j}\|_p < \infty$, so $g \in \mathcal{F}^p_{\varphi_j}$. On $B(0, R - 1)$, $g = f - \tilde{u}$, so
   $$
   \|g\|_{\varphi_j, p}
   \ge \|g e^{-\varphi_j}\|_{L^p(B(0, R - 1))}
   \ge \|f e^{-\varphi_j}\|_{L^p(B(0, R - 1))} - \|\tilde{u} e^{-\varphi_j}\|_p
   \ge e^{-\eta}\cdot\frac{3}{4} - 2 C_A' C_\chi \varepsilon
   \ge \frac{7}{8}\cdot\frac{3}{4} - \frac{1}{8} = \frac{17}{32} \ge \frac{1}{2}.
   $$

5. *Three-region partition of $\Gamma_j$ and upper bound on $\|g|\Gamma_j\|_{\varphi_j, p}$:*  
   Partition $\Gamma_j = \beta_1 \sqcup \beta_2 \sqcup \beta_3$ into:
   - $\beta_1 := \Gamma_j \cap \overline{B}(0, R - 2)$ (interior: $\bigcup_{\gamma \in \beta_1} B(\gamma, 1) \subseteq B(0, R - 1)$);
   - $\beta_2 := \Gamma_j \cap \{z : R - 2 < |z| < R + 1\}$ (corona: $\bigcup_{\gamma \in \beta_2} B(\gamma, 1) \subseteq \{R - 3 < |z| < R + 2\}$);
   - $\beta_3 := \Gamma_j \cap \{z : |z| \ge R + 1\}$ (exterior: $\bigcup_{\gamma \in \beta_3} B(\gamma, 1) \subseteq \{|z| > R\}$).

   We estimate $\|g|\beta_k\|_{\varphi_j, p}$ for each $k = 1, 2, 3$:
   - *Exterior $\beta_3$:* Since $g = -\tilde{u}$ is holomorphic on $\bigcup_{\gamma \in \beta_3} B(\gamma, 1)$, $(\star)$ gives
     $$
     \|g|\beta_3\|_{\varphi_j, p} = \|\tilde{u}|\beta_3\|_{\varphi_j, p} \le C_{\mathrm{loc}}\,\|\tilde{u} e^{-\varphi_j}\|_p \le 2 C_{\mathrm{loc}} C_A' C_\chi \varepsilon.
     $$
   - *Corona $\beta_2$:* Since $g = h - \tilde{u}$ is entire, $(\star)$ gives
     $$
     \|g|\beta_2\|_{\varphi_j, p}
     \le C_{\mathrm{loc}}\,\|g e^{-\varphi_j}\|_{L^p(\{R - 3 < |z| < R + 2\})}
     \le C_{\mathrm{loc}}\Bigl(\|h e^{-\varphi_j}\|_{L^p(\{R - 3 < |z| < R + 2\})} + \|\tilde{u} e^{-\varphi_j}\|_p\Bigr).
     $$
     Since $0 \le \chi \le 1$ and $|\varphi_j - \psi| \le \eta$ on $\overline{B}(0, R + 3)$,
     $$
     \|h e^{-\varphi_j}\|_{L^p(\{R - 3 < |z| < R + 2\})}
     \le e^\eta \|f e^{-\psi}\|_{L^p(\{|z| \ge R - 3\})} \le 2\varepsilon.
     $$
     Hence $\|g|\beta_2\|_{\varphi_j, p} \le C_{\mathrm{loc}}(2 + 2 C_A' C_\chi)\varepsilon$.
   - *Interior $\beta_1$ (fixing the $h|_{\beta'}$ typo of NOTEBOOK N-11):* On $\beta_1$, $g = f - \tilde{u}$, so by Minkowski's inequality in $\ell^p_{\varphi_j}(\beta_1)$,
     $$
     \|g|\beta_1\|_{\varphi_j, p} \le \|f|\beta_1\|_{\varphi_j, p} + \|\tilde{u}|\beta_1\|_{\varphi_j, p}.
     $$
     Because $\tilde{u}$ is holomorphic on $\bigcup_{\gamma \in \beta_1} B(\gamma, 1) \subseteq B(0, R - 1)$, $(\star)$ yields
     $$
     \|\tilde{u}|\beta_1\|_{\varphi_j, p} \le C_{\mathrm{loc}}\,\|\tilde{u} e^{-\varphi_j}\|_p \le 2 C_{\mathrm{loc}} C_A' C_\chi \varepsilon.
     $$
     For $\|f|\beta_1\|_{\varphi_j, p}$: every $\gamma \in \beta_1 \subseteq \Gamma_j \cap D'$ has $\operatorname{dist}(\gamma, \partial D') \ge 1 > \rho$, so by our choice of $j$ there exists $\lambda(\gamma) \in \Lambda \cap D'$ with $|\gamma - \lambda(\gamma)| < \rho$. The map $\gamma \mapsto \lambda(\gamma)$ is **injective** on $\beta_1$: if $\lambda(\gamma) = \lambda(\gamma')$ for $\gamma \ne \gamma' \in \beta_1$, then $|\gamma - \gamma'| < 2\rho < \frac{2}{3}\delta_0 < \delta_0$, contradicting $\delta_0$-separation of $\Gamma_j$. Moreover $|\beta_1| \le N_R$. By uniform continuity of $|f|e^{-\psi}$ on $D'$ and $|\varphi_j - \psi| \le \eta$ on $D'$, for every $\gamma \in \beta_1$:
     $$
     |f(\gamma)| e^{-\varphi_j(\gamma)}
     \le e^\eta |f(\gamma)| e^{-\psi(\gamma)}
     \le 2\left(|f(\lambda(\gamma))| e^{-\psi(\lambda(\gamma))} + \frac{\varepsilon}{N_R + 1}\right).
     $$
     Applying Minkowski's inequality on the finite set $\beta_1$ and using injectivity of $\gamma \mapsto \lambda(\gamma)$ into $\Lambda$ together with $|\beta_1|^{1/p_0} \le |\beta_1| \le N_R < N_R + 1$:
     $$
     \|f|\beta_1\|_{\varphi_j, p}
     \le 2\left(\|f|\Lambda\|_{\psi, p} + |\beta_1|^{1/p_0}\frac{\varepsilon}{N_R + 1}\right)
     \le 2(\varepsilon + \varepsilon) = 4\varepsilon.
     $$
     Thus $\|g|\beta_1\|_{\varphi_j, p} \le (4 + 2 C_{\mathrm{loc}} C_A' C_\chi)\varepsilon$.

6. *Contradiction:* Since $(a^{p_0} + b^{p_0} + c^{p_0})^{1/p_0} \le a + b + c$ for $a, b, c \ge 0$ and $p_0 \ge 1$,
   $$
   \frac{1}{2} \le \|g\|_{\varphi_j, p} \le C_0 \|g|\Gamma_j\|_{\varphi_j, p}
   \le C_0\bigl(\|g|\beta_1\|_{\varphi_j, p} + \|g|\beta_2\|_{\varphi_j, p} + \|g|\beta_3\|_{\varphi_j, p}\bigr)
   \le C_0\bigl(4 + C_{\mathrm{loc}}(2 + 6 C_A' C_\chi)\bigr)\varepsilon \le \frac{1}{4},
   $$
   contradiction! Thus $\|f|\Lambda\|_{\psi, p} \ge \varepsilon_0$ for every unit-norm $f \in \mathcal{F}^p_\psi$, proving `IsSampling ψ p Λ`.

---

### Case 2: $p = \infty$ (via `isSampling_top_iff_zero`, no corona split needed — NOTEBOOK N-11)

By `isSampling_top_iff_zero` applied to $(\psi, \nu)$, `IsSampling ψ ∞ Λ` is equivalent to `IsSamplingZero ψ Λ`. By homogeneity, it suffices to prove that for
$$
\varepsilon_0 := \min\!\left(\frac{1}{4},\; \frac{1}{32 C_A' C_\chi},\; \frac{1}{4 C_0(3 + 2 C_A' C_\chi)}\right) > 0,
$$
every $f \in \mathcal{F}^{\infty, 0}_\psi$ with $\|f\|_{\psi, \infty} = 1$ satisfies $\|f|\Lambda\|_{\psi, \infty} \ge \varepsilon_0$.

Suppose for contradiction that $f \in \mathcal{F}^{\infty, 0}_\psi$ satisfies $\|f\|_{\psi, \infty} = 1$ and $\|f|\Lambda\|_{\psi, \infty} < \varepsilon := \varepsilon_0$.

1. *Cutoff radius $R$:* Since $|f(z)| e^{-\psi(z)} \to 0$ as $|z| \to \infty$ (`MemFockZero`), choose $R > 3$ such that
   - $|f(z)| e^{-\psi(z)} \le \varepsilon$ for all $|z| \ge R - 1$;
   - since $\sup_z |f(z)| e^{-\psi(z)} = 1 > 3/4$ and $\varepsilon \le 1/4$, there exists $z_0 \in B(0, R - 1)$ with $|f(z_0)| e^{-\psi(z_0)} \ge 3/4$.

   Let $\chi := \chi_R$ and $h := \chi f$.

2. *Choice of $j$:* Fix $\eta > 0$ with $e^\eta \le 4/3$ (so $e^{-\eta} \ge 3/4$). Let $D'' := \overline{B}(0, R + 1)$. By uniform continuity of $|f| e^{-\psi}$ on the compact disc $D''$, pick $\rho \in (0, 1/2)$ such that $z, w \in D''$ and $|z - w| < \rho$ imply $\bigl||f(z)| e^{-\psi(z)} - |f(w)| e^{-\psi(w)}\bigr| \le \varepsilon$. Choose $j \in \mathbb{N}$ such that:
   - $|\varphi_j(z) - \psi(z)| \le \eta$ for all $z \in D''$;
   - $[(\Gamma_j \cap D'') \cup \partial D'',\; (\Lambda \cap D'') \cup \partial D''] < \mathrm{ofReal}(\rho)$.

3. *Solving $\bar{\partial} u = f\,\bar{\partial}\chi$ in $L^\infty_{\varphi_j}$ and upgrading to a pointwise bound:*  
   The datum $F := f\,\bar{\partial}\chi$ is supported in $\{R - 1 \le |z| \le R\} \subseteq D''$, where $|F(z)| e^{-\varphi_j(z)} \le C_\chi e^\eta \varepsilon \le \frac{4}{3} C_\chi \varepsilon \le 2 C_\chi \varepsilon$. By `theoremA` for $p = \infty$ and weight $\varphi_j$, there exists a weak solution $u$ of $\bar{\partial} u = F$ on $\mathbb{C}$ with essential supremum
   $$
   \|u e^{-\varphi_j}\|_{L^\infty(\sigma)} \le 2 C_A' C_\chi \varepsilon.
   $$
   As in Case 1, $\bar{\partial}(h - u) = 0$ weakly on $\mathbb{C}$, so by `BOC.weyl_dbar` there exists an entire function $g : \mathbb{C} \to \mathbb{C}$ with $g = h - u$ a.e. Set $\tilde{u} := h - g$; then $\tilde{u}$ is **continuous everywhere** on $\mathbb{C}$ and equals $u$ a.e., so the continuous function $z \mapsto |\tilde{u}(z)| e^{-\varphi_j(z)}$ satisfies the **everywhere pointwise** bound
   $$
   |\tilde{u}(z)| e^{-\varphi_j(z)} \le 2 C_A' C_\chi \varepsilon \qquad \forall\,z \in \mathbb{C}.
   $$
   (Indeed, if $|\tilde{u}(z)| e^{-\varphi_j(z)} > 2 C_A' C_\chi \varepsilon$ at some point $z$, continuity would force the strict inequality on an open ball of positive Lebesgue measure, contradicting the $L^\infty$ essential supremum bound.)

4. *Lower bound on $\|g\|_{\varphi_j, \infty}$:*  
   For all $z \in \mathbb{C}$, $|g(z)| e^{-\varphi_j(z)} \le |h(z)| e^{-\varphi_j(z)} + |\tilde{u}(z)| e^{-\varphi_j(z)} \le e^\eta + 2 C_A' C_\chi \varepsilon < \infty$, so $g \in \mathcal{F}^\infty_{\varphi_j}$. At $z_0 \in B(0, R - 1)$ (where $\chi(z_0) = 1$),
   $$
   \|g\|_{\varphi_j, \infty}
   \ge |g(z_0)| e^{-\varphi_j(z_0)}
   \ge |f(z_0)| e^{-\varphi_j(z_0)} - |\tilde{u}(z_0)| e^{-\varphi_j(z_0)}
   \ge e^{-\eta}\cdot\frac{3}{4} - 2 C_A' C_\chi \varepsilon
   \ge \frac{9}{16} - \frac{1}{16} = \frac{1}{2}.
   $$

5. *Upper bound on $\|g|\Gamma_j\|_{\varphi_j, \infty}$ (no corona split needed):*  
   Let $\gamma \in \Gamma_j$:
   - If $|\gamma| \ge R$: then $\chi(\gamma) = 0$, so $g(\gamma) = -\tilde{u}(\gamma)$, hence $|g(\gamma)| e^{-\varphi_j(\gamma)} \le 2 C_A' C_\chi \varepsilon$.
   - If $|\gamma| < R$: then $\gamma \in \Gamma_j \cap D''$ and $\operatorname{dist}(\gamma, \partial D'') \ge 1 > \rho$, so by our choice of $j$ there exists $\lambda \in \Lambda \cap D''$ with $|\gamma - \lambda| < \rho$. Since $0 \le \chi(\gamma) \le 1$,
     $$
     \begin{aligned}
     |g(\gamma)| e^{-\varphi_j(\gamma)}
     &\le |f(\gamma)| e^{-\varphi_j(\gamma)} + |\tilde{u}(\gamma)| e^{-\varphi_j(\gamma)} \\
     &\le e^\eta\bigl(|f(\lambda)| e^{-\psi(\lambda)} + \varepsilon\bigr) + 2 C_A' C_\chi \varepsilon \\
     &\le \frac{4}{3}(\varepsilon + \varepsilon) + 2 C_A' C_\chi \varepsilon
     \le (3 + 2 C_A' C_\chi)\varepsilon.
     \end{aligned}
     $$
   Hence $\|g|\Gamma_j\|_{\varphi_j, \infty} \le (3 + 2 C_A' C_\chi)\varepsilon$.

6. *Contradiction:* Applying the sampling inequality for $(\Gamma_j, \varphi_j)$ to $g \in \mathcal{F}^\infty_{\varphi_j}$ yields
   $$
   \frac{1}{2} \le \|g\|_{\varphi_j, \infty} \le C_0 \|g|\Gamma_j\|_{\varphi_j, \infty} \le C_0(3 + 2 C_A' C_\chi)\varepsilon \le \frac{1}{4},
   $$
   contradiction! Thus `IsSamplingZero ψ Λ` holds, and by `isSampling_top_iff_zero`, `IsSampling ψ ∞ Λ`. $\blacksquare$

---

## 4. Theorem 3 — Beurling's Uniqueness Characterization of $\mathcal{F}^\infty_\varphi$-Sampling

*(Note: The hypothesis `hΓ : IsClosed Γ` is kept in `theorem3` for exact fidelity to the printed paper's statement on p. 256 and `comparator/statements.lean`, though neither direction of the proof uses it.)*

#### Theorem (`BD.theorem3`)

```lean
/-- **Theorem 3 (p. 256):** A closed set `Γ ⊆ ℂ` is sampling for `𝓕^∞_φ` if and only if for every
`(Λ, ψ) ∈ W(Γ, φ)`, `Λ` is a set of uniqueness for `𝓕^∞_ψ`. -/
theorem theorem3 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsClosed Γ) :
    IsSampling φ ∞ Γ ↔ ∀ p ∈ WeakLimitSet μ Γ, IsUniquenessSet p.2 ∞ p.1 := sorry
```

#### Detailed Proof

**Direction ($\Rightarrow$): Sampling $\implies$ every weak limit is a uniqueness set.**  
Assume `hS : IsSampling φ ∞ Γ` and let $(\Lambda, \psi) \in W(\Gamma, \varphi)$, with `hΛ : IsClosed Λ` and $a : \mathbb{N} \to \mathbb{C}$ such that $(\Gamma - a_j) \rightharpoonup \Lambda$ and $\varphi_{a_j} \to \psi$ locally uniformly.

1. By **Proposition 2** (`BD.prop2 hφ le_top hS`), there exists a uniformly separated subsequence $\Gamma' \subseteq \Gamma$ which is also sampling for $\mathcal{F}^\infty_\varphi$.
2. By `exists_subseq_tendstoCompactwise`, extract a strictly monotone $\sigma : \mathbb{N} \to \mathbb{N}$ and a closed set $\Lambda' \subseteq \mathbb{C}$ such that $(\Gamma' - a_{\sigma(j)}) \rightharpoonup \Lambda'$.
3. *Inclusion $\Lambda' \subseteq \Lambda$:* Take any $z \in \Lambda'$. By `tendstoCompactwise_iff_fell` (Condition (F1)) for $(\Gamma' - a_{\sigma(j)}) \rightharpoonup \Lambda'$, there exists a sequence $w_k \in \Gamma' - a_{\sigma(\rho(k))}$ (for some strictly monotone $\rho$) with $w_k \to z$. Since $\Gamma' \subseteq \Gamma$, we have $w_k \in \Gamma - a_{\sigma(\rho(k))}$, and since $(\Gamma - a_j) \rightharpoonup \Lambda$, Condition (F2) of `tendstoCompactwise_iff_fell hΛ` implies $z \in \Lambda$.
4. Because $\varphi_{a_{\sigma(j)}} \to \psi$ locally uniformly as well, we have $(\Lambda', \psi) \in W(\Gamma', \varphi)$.
5. By **Lemma 3** (`BD.lemma3 hφ le_top hsep' hS'`), $\Lambda'$ is a sampling sequence for $\mathcal{F}^\infty_\psi$: there exists $C > 0$ such that $\|f\|_{\psi, \infty} \le C\,\|f|\Lambda'\|_{\psi, \infty}$ for all $f \in \mathcal{F}^\infty_\psi$.
6. If $f \in \mathcal{F}^\infty_\psi$ vanishes on $\Lambda$, then it vanishes on $\Lambda' \subseteq \Lambda$, so $\|f\|_{\psi, \infty} \le C \cdot 0 = 0$, hence $f = 0$. Therefore `IsUniquenessSet ψ ∞ Λ`.

**Direction ($\Leftarrow$): Beurling's Montel argument.**  
Assume `IsUniquenessSet ψ ∞ Λ` for every $(\Lambda, \psi) \in W(\Gamma, \varphi)$, and suppose for contradiction that $\Gamma$ is **not** sampling for $\mathcal{F}^\infty_\varphi$.

1. *Building a contradicting sequence of unit-norm functions:*  
   Because $p = \infty$, the first conjunct `p ≠ ∞ → ...` in `IsSampling φ ∞ Γ` is vacuous. Thus `¬ IsSampling φ ∞ Γ` means that for every $j \in \mathbb{N}$ (taking $C = j + 1 > 0$), there exists $f_j \in \mathcal{F}^\infty_\varphi$ with
   $$
   \|f_j\|_{\varphi, \infty} > (j + 1)\,\|f_j|\Gamma\|_{\varphi, \infty}.
   $$
   In particular $0 < \|f_j\|_{\varphi, \infty} < \infty$. Rescaling $f_j$ by $(\|f_j\|_{\varphi, \infty}.\mathrm{toReal})^{-1}$, we may assume without loss of generality that for every $j \in \mathbb{N}$:
   - $f_j \in \mathcal{F}^\infty_\varphi$ with $\|f_j\|_{\varphi, \infty} = 1$, i.e., $|f_j(z)| e^{-\varphi(z)} \le 1$ for all $z \in \mathbb{C}$;
   - $|f_j(\gamma)| e^{-\varphi(\gamma)} \le \frac{1}{j + 1}$ for all $\gamma \in \Gamma$.

2. *Re-centering near a point of large modulus via $T_{a_j}$:*  
   Since $\sup_{z \in \mathbb{C}} |f_j(z)| e^{-\varphi(z)} = 1 > 1/2$, pick for each $j \in \mathbb{N}$ a point $a_j \in \mathbb{C}$ such that
   $$
   |f_j(a_j)| e^{-\varphi(a_j)} \ge \frac{1}{2}.
   $$
   Apply `exists_translation_holo hφ (a j)` to obtain an entire function $q_j$ with $\operatorname{Re} q_j(z) = \varphi_{a_j}(z) - \varphi(z + a_j)$, and define
   $$
   g_j(z) := (T_{a_j} f_j)(z) = e^{q_j(z)} f_j(z + a_j).
   $$
   By `translation_isometry`:
   - $g_j$ is entire and $|g_j(z)| \le e^{\varphi_{a_j}(z)}$ for all $z \in \mathbb{C}$;
   - $|g_j(0)| e^{-\varphi_{a_j}(0)} = |f_j(a_j)| e^{-\varphi(a_j)} \ge \frac{1}{2}$ (in fact $\varphi_{a_j}(0) = 0$, so $|g_j(0)| \ge 1/2$);
   - $|g_j(w)| e^{-\varphi_{a_j}(w)} \le \frac{1}{j + 1}$ for all $w \in \Gamma_j := \Gamma - a_j$.

3. *Joint subsequence extraction:*
   - By `exists_subseq_phiTrans_tendsto hφ a`, extract $\sigma_1$ (strictly monotone) and $\psi$ (continuous, with `IsBoundedLapWeight ψ ν m M`) such that $\varphi_{a_{\sigma_1(j)}} \to \psi$ locally uniformly.
   - By `exists_subseq_tendstoCompactwise`, extract a further subsequence $\sigma_2 = \sigma_1 \circ \tau_2$ and a closed set $\Lambda \subseteq \mathbb{C}$ such that $\Gamma_{\sigma_2(j)} \rightharpoonup \Lambda$. Notice $(\Lambda, \psi) \in W(\Gamma, \varphi)$.
   - By Montel compactness (`BD.exists_subseq_tendstoLocallyUniformly_fock`, with constant $C = 1$), extract a further subsequence $\sigma = \sigma_2 \circ \tau_3$ and an entire function $g : \mathbb{C} \to \mathbb{C}$ such that $g_{\sigma(j)} \to g$ locally uniformly on $\mathbb{C}$ and
     $$
     |g(z)| \le e^{\psi(z)} \qquad \forall\,z \in \mathbb{C}.
     $$
     In particular $g \in \mathcal{F}^\infty_\psi$ with $\|g\|_{\psi, \infty} \le 1$.

4. *Nontriviality $g \ne 0$:*  
   Since $g_{\sigma(j)}(0) \to g(0)$ and $\varphi_{a_{\sigma(j)}}(0) \to \psi(0)$ (both equal $0$),
   $$
   |g(0)| e^{-\psi(0)} = \lim_{j \to \infty} |g_{\sigma(j)}(0)| e^{-\varphi_{a_{\sigma(j)}}(0)} \ge \frac{1}{2} > 0,
   $$
   so $g(0) \ne 0$, hence $g \ne 0$.

5. *Vanishing on $\Lambda$:*  
   Fix any $\lambda \in \Lambda$ and any $\varepsilon > 0$. On the compact disc $\overline{B}(\lambda, 1)$:
   - $g_{\sigma(j)} \to g$ and $\varphi_{a_{\sigma(j)}} \to \psi$ uniformly, so the continuous weighted moduli $w \mapsto |g_{\sigma(j)}(w)| e^{-\varphi_{a_{\sigma(j)}}(w)}$ converge uniformly on $\overline{B}(\lambda, 1)$ to $w \mapsto |g(w)| e^{-\psi(w)}$;
   - by continuity of $|g| e^{-\psi}$ at $\lambda$, choose $r \in (0, 1]$ such that $|w - \lambda| < r \implies \bigl||g(w)| e^{-\psi(w)} - |g(\lambda)| e^{-\psi(\lambda)}\bigr| < \varepsilon/3$.

   By `tendstoCompactwise_iff_fell` (Condition (F1)) applied to $\Gamma_{\sigma(j)} \rightharpoonup \Lambda$ at $\lambda \in \Lambda$, choose $j$ sufficiently large that simultaneously:
   - $\sup_{w \in \overline{B}(\lambda, 1)} \bigl||g_{\sigma(j)}(w)| e^{-\varphi_{a_{\sigma(j)}}(w)} - |g(w)| e^{-\psi(w)}\bigr| < \varepsilon/3$;
   - $\frac{1}{\sigma(j) + 1} < \varepsilon/3$;
   - there exists $w \in \Gamma_{\sigma(j)}$ with $|w - \lambda| < r \le 1$.

   Then
   $$
   \begin{aligned}
   |g(\lambda)| e^{-\psi(\lambda)}
   &\le \bigl||g(\lambda)| e^{-\psi(\lambda)} - |g(w)| e^{-\psi(w)}\bigr|
      + \bigl||g(w)| e^{-\psi(w)} - |g_{\sigma(j)}(w)| e^{-\varphi_{a_{\sigma(j)}}(w)}\bigr|
      + |g_{\sigma(j)}(w)| e^{-\varphi_{a_{\sigma(j)}}(w)} \\
   &< \frac{\varepsilon}{3} + \frac{\varepsilon}{3} + \frac{\varepsilon}{3} = \varepsilon.
   \end{aligned}
   $$
   Since $\varepsilon > 0$ is arbitrary, $|g(\lambda)| e^{-\psi(\lambda)} = 0$, hence $g(\lambda) = 0$.

Thus $g \in \mathcal{F}^\infty_\psi$ is a nonzero entire function vanishing on $\Lambda$, contradicting `IsUniquenessSet ψ ∞ Λ`. Therefore `IsSampling φ ∞ Γ`. $\blacksquare$
