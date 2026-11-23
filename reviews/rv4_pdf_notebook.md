# Independent Referee Report (`rv4`): Authoritative PDF Faithfulness, `NOTEBOOK.md`, and Tau Ceti Correctness Audit

**Audited sources:**
- Authoritative printed PDF: J. Ortega-Cerdà and K. Seip, *Beurling-type density theorems for weighted $L^p$ spaces of entire functions*, J. Analyse Math. **75** (1998), 247–266 (rendered PNG pages `/tmp/pages/p-01.png`–`/tmp/pages/p-20.png`, verified page by page).
- Preliminary TeX preprint: [`literature/kseip11.tex`](file:///home/quim/cloud/papers/Lean/MR1655834/literature/kseip11.tex).
- Formalization notebook: [`NOTEBOOK.md`](file:///home/quim/cloud/papers/Lean/MR1655834/NOTEBOOK.md).
- Definitions & comparator statements: [`BeurlingDensity/Defs.lean`](file:///home/quim/cloud/papers/Lean/MR1655834/BeurlingDensity/Defs.lean) and [`comparator/statements.lean`](file:///home/quim/cloud/papers/Lean/MR1655834/comparator/statements.lean).

---

## Executive Summary & Verdict

| Area | Critical | Major | Minor | Overall Assessment |
|---|---:|---:|---:|---|
| `BeurlingDensity/Defs.lean` | 0 | 0 | 2 | **PASS** — Faithful, non-vacuous, verified sign/scaling against Mathlib `Laplacian.laplacian`. |
| `comparator/statements.lean` | 0 | 0 | 3 | **PASS** — Every named result (Theorems 1, 2, 3, A, B; Lemmas 1, 3–8; Props 1–4; Cors 1–2; §2 remark) present and faithful (with necessary errata fixes). |
| `NOTEBOOK.md` (P-01..P-09 & N-01..N-24) | 0 | 3 | 3 | **NEEDS REVISION** — P-06 is **refuted** by 3× PDF zoom; Sec. 2 table IDs are shifted by +1/+2 from N-18 onward; N-18/Sec. 2 falsely claims $M_\Gamma \ge 1$ always. |
| Missed PDF errata / gaps / diffs | 0 | 1 | 21 | Several PDF gaps/typos (notably $p = \infty$ omitted/nonsensical in §6 Lemmas 6–7) and TeX-vs-PDF diffs were missed by `NOTEBOOK.md`. |

---

## 1. Categorized Findings

### CRITICAL Findings
None. No vacuous definitions, wrong signs, weakened main theorems, or missing results were found in `BeurlingDensity/Defs.lean` or `comparator/statements.lean`.

### MAJOR Findings

#### M-01 [MAJOR] — `NOTEBOOK.md` entry `P-06` is **REFUTED** by direct inspection of PDF p. 256
- **Claim in `NOTEBOOK.md` (lines 36–37):** *"TeX prints `_{\phi_{a_j,p}}`; the PDF fixes the subscript to `_{\phi_{a_j},p}`."*
- **Visual verification (`/tmp/pages/p-10.png`, p. 256, line 2, verified at 3× nearest-neighbor zoom):** The printed PDF **retains the exact same subscript error** $\|u|\beta'\|_{\phi_{a_j,p}}$: `,p` is set in tiny scriptscript size on the same lowered baseline as $a_j$ (a subscript of $\phi$), in stark contrast to lines 4 and 5 of the exact same page ($\|h|_\beta\|_{\phi_{a_j},p}$ and $\|h-u|(\Gamma - a_j)\|_{\phi_{a_j},p}$), where `,p` is clearly larger (script size) and aligned with $\phi$.
- **Action:** Delete `P-06` from Section 1 and move this typo into `N-11` as a printed-PDF typo.

#### M-02 [MAJOR] — Broken cross-reference numbering in `NOTEBOOK.md` Section 2 summary table
- **Location:** [`NOTEBOOK.md`](file:///home/quim/cloud/papers/Lean/MR1655834/NOTEBOOK.md#L50-L59) vs Section 3 ([lines 240–325](file:///home/quim/cloud/papers/Lean/MR1655834/NOTEBOOK.md#L240-L325)).
- **Mismatch:** Starting after `N-16`, every row ID in Section 2's "Main errata at a glance" table is shifted by +1 or +2 relative to Section 3 (whereas `comparator/statements.lean` cites Section 3's IDs `N-18`, `N-19`, `N-20`, `N-22`):
  - Table `N-19` (§6, Lemma 5, p. 260) $\leftrightarrow$ Section 3 **`N-18`** (and the parenthetical *"Same for Lemma 7 (N-22)"* should cite **`N-20`**, since Section 3 `N-22` is Lemma 8!).
  - Table `N-20` (§6, Lemma 6, pp. 261–262) $\leftrightarrow$ Section 3 **`N-19`**.
  - Table `N-23` (§6, pp. 263–264, Jensen + convolution) $\leftrightarrow$ Section 3 **`N-21`** (Section 3 `N-23` is §7 point removal).
  - Table `N-24` (§7, Lemma 8, p. 264) $\leftrightarrow$ Section 3 **`N-22`** (Section 3 `N-24` is §8 `0 < p < 1`).
- **Additional classification inconsistencies in `NOTEBOOK.md`:**
  - `N-18` (Lemma 5) is typed `(G, ...)` in Section 3 even though bullet 1 says *"False for large $\varepsilon$"* and Section 2 classifies it as `E`.
  - `N-17` (Prop 4, false for $p = \infty$ without finite union of separated sequences) is typed `(G/T, ...)` rather than `(E/G/T, ...)`.
  - `N-24` (typed `E` in Section 3) is omitted from Section 2's errata table.

#### M-03 [MAJOR] — Mathematically false justification in `NOTEBOOK.md` for Lemma 5 / Lemma 7 (`M_Γ ≥ 1`)
- **Claim in `NOTEBOOK.md`:**
  - Section 2 (line 56): *"The bound `K / ε^α` fails as `ε → ∞` (interpolation constant is always `≥ 1`); holds for `0 < ε ≤ 1` (or as `K(1 + ε^{-α})` for all `ε > 0`). Same for Lemma 7."*
  - Section 3 `N-18.1` (lines 241–243): *"As `ε → ∞`, `∑_m e^{-ε|z - γ_m|²} → 1` (at `z = γ_k`), so the interpolation constant cannot decay like `K / ε^α → 0`."*
- **Refutation for $1 \le p < \infty$:** The interpolation constant $M_\Gamma$ is **NOT** always $\ge 1$ for $1 \le p < \infty$; in fact it decays like $\Theta(\varepsilon^{-1/p}) \to 0$ as $\varepsilon \to \infty$!
  - **Explicit counterexample:** Let $\phi(z) = |z|^2$, $\Gamma = \{0\}$, and $\psi_\varepsilon(z) = (1+\varepsilon)|z|^2$. For any $a_0 \in \mathbb{C}$, the constant function $f \equiv a_0$ interpolates $a_0$ at $0$ with
    $$\|f\|_{\psi_\varepsilon, p} = |a_0| \left(\int_{\mathbb{C}} e^{-p(1+\varepsilon)|z|^2}\,d\sigma\right)^{1/p} = |a_0| \left(\frac{\pi}{p(1+\varepsilon)}\right)^{1/p} = \left(\frac{\pi}{p(1+\varepsilon)}\right)^{1/p} \|a|\Gamma\|_{\psi_\varepsilon, p} \xrightarrow{\varepsilon\to\infty} 0.$$
  - Conversely, subharmonicity of $|f|^p$ on $D(0, (p(1+\varepsilon))^{-1/2})$ shows $M_\Gamma(\phi + \varepsilon|z|^2) \ge c_p (1 + \varepsilon)^{-1/p}$ for every nonempty $\Gamma$ and $1 \le p < \infty$, while $M_\Gamma(\phi + \varepsilon|z|^2) \ge 1$ holds for $p = \infty$.
  - **Consequence for Lemma 5's printed statement:**
    - For **$p = \infty$**, $M_\Gamma \ge 1$ *does* hold, so $K/\varepsilon^\alpha$ is genuinely **false** as $\varepsilon \to \infty$ for every $\alpha > 0$.
    - For **$p = 1$**, the direct linear operator $L(b)(z) = \sum b_m f_m(z) e^{2\varepsilon(\bar\gamma_m z - |\gamma_m|^2)}$ gives $\|L(b)\|_{\psi_\varepsilon, 1} \le (\pi C M_\Gamma / \varepsilon) \|b|\Gamma\|_{\psi_\varepsilon, 1}$ for **all $\varepsilon > 0$** (even $\varepsilon \to \infty$), so Lemma 5 with $\alpha = 1$ is actually **true for all $\varepsilon > 0$** when $p = 1$!
    - For **$1 < p < \infty$**, $K/\varepsilon^\alpha$ fails as $\varepsilon \to \infty$ for every $\alpha > 1/p$ (including $\alpha = 1$ and the paper's $\alpha \ge 2$), while the paper's two-step proof ($p \to \infty \to p$ with $M_\Gamma/\varepsilon^2$) fails as $\varepsilon \to \infty$ for all $1 \le p \le \infty$.
  - **Note on `comparator/statements.lean`:** Restricting `lemma5` (with $\alpha = 1$, uniform in $1 \le p' \le \infty$) and `lemma7` (with $\alpha = 3/2$) to $0 < \varepsilon \le 1$ is still completely correct and necessary for $p = \infty$ and for explicit exponents $\alpha = 1, 3/2$ when $p > 1$. Only `NOTEBOOK.md`'s explanation needs correcting.

#### M-04 [MAJOR] — Missed $p = \infty$ gaps in printed PDF §6 (Lemmas 6 & 7, pp. 261–262) and §3 (p. 254)
- **Location:** PDF pp. 254, 260–262 (`/tmp/pages/p-08.png`, `p-14.png`, `p-15.png`, `p-16.png`).
- **Issue:** Section 6 proves Theorem 2 for all $1 \le p \le \infty$, and Lemmas 5, 6, 7 never restrict to $p < \infty$. Yet:
  1. **Lemma 6 (p. 261)** defines $\Gamma'$ to be *"$\delta^p$-close to $\Gamma$ (i.e. $|\gamma_n - \gamma_n'| < \delta^p$ for all $n$)"* — which is **undefined/meaningless for $p = \infty$** — and its proof exclusively uses $\ell^p$ sums and eq. (3.4) (which only holds for $p < \infty$, not the $\sup$ inequality on p. 253).
  2. **Lemma 7's proof (p. 262)** exclusively uses eq. (3.3) ($\sum e^{-p\phi(\gamma_n)}|g(\gamma_n)|^p / |\gamma - \gamma_n|^p$) and $|z - a|^p e^{-\varepsilon|z-a|^2} < \varepsilon^{-p/2}$, omitting the $p = \infty$ case.
  3. **Lemma 5's proof (pp. 260–261):** Step 2 assumes $p < \infty$ (omitting the observation that Step 1 already yields a linear interpolating operator for $p = \infty$).
  4. **Definition of $M_\Gamma$ (p. 254):** Writes only $\|f\|_{\phi,p}^p \le M^p \sum |a_n|^p e^{-p\phi(\gamma_n)}$, omitting $p = \infty$.
- **Note:** `comparator/statements.lean` handles all $1 \le p \le \infty$ cleanly (and N-19.4's repaired Lemma 6 works directly with $|\gamma_n - \gamma_n'| < \delta$ for all $1 \le p \le \infty$), so only `NOTEBOOK.md` needs to document these $p = \infty$ gaps in the printed PDF.

---

### MINOR Findings

#### m-01 [MINOR] — Undocumented regularity/uniformity nuances in `Defs.lean` and `comparator/statements.lean`
1. **`IsGenSubharmonicWeight` / `general_weight_reduction` (`Defs.lean` lines 74–79, `statements.lean` lines 50–55):** `IsGenSubharmonicWeight` extends `IsSubharmonicWeight`, which requires `Continuous φ`. However, a subharmonic function with bounded local logarithmic potential need **not** be continuous (only upper semicontinuous and locally bounded): for example, take $\mu = \sum_{n=1}^\infty c_n \sigma_{r_n}$ where $\sigma_{r_n}$ is normalized arc-length measure on $|w - 2^{-n}| = r_n$ with $c_n = 2^{-n}$ and $r_n = \exp(-2^n)$; then $\sup_z \int_{D(z,1)} \log(1/|z-\zeta|)\,d\mu(\zeta) < \infty$, yet $u(z) = -\int \log(1/|z-\zeta|)\,d\mu(\zeta)$ satisfies $u(2^{-m}) \to u(0) - 1 \ne u(0)$, so $u$ is discontinuous at $0$. This adds a slight continuity hypothesis to the §2 remark (`general_weight_reduction`), undocumented in `N-02`. It has **zero** impact on any main theorem (`IsBoundedLapWeight` automatically implies $\phi \in C^{1,\alpha} \subset C^0$).
2. **`WeakLimitSet` (`Defs.lean` lines 208–211):** Omits the printed PDF's requirement $\Delta\phi_{a_j} \to \Delta\psi$ uniformly on compacts (p. 255). Whenever $\Delta\phi$ is uniformly Lipschitz, Arzelà–Ascoli + uniqueness of distributional limits implies $\Delta\phi_{a_j} \to \Delta\psi$ locally uniformly *automatically*, so `WeakLimitSet` coincides with the PDF's $W(\Gamma,\phi)$; for general `IsBoundedLapWeight`, dropping this condition makes `lemma3` and `theorem3` work without Lipschitz regularization. Worth documenting in `NOTEBOOK.md` (`N-10`).
3. **`lemma1_grad` (`statements.lean` lines 67–73):** Assumes `ContDiff ℝ 2 φ` + `∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M` rather than `IsBoundedLapWeight φ μ m M`. This matches the PDF's §2 standing assumption that $\Delta\phi$ is uniformly Lipschitz (since $\Delta\phi \in C^{0,1} \implies \phi \in C^{2,\alpha} \subset C^2$), though `lemma1_grad` also holds for non-$C^2$ `IsBoundedLapWeight` (which are $C^{1,\alpha}$). Undocumented in `N-04`.
4. **`lemma5` (`statements.lean` lines 153–158):** Quantifies `∃ K` inside `Γ`, rather than uniformly over all `Γ` with `interpConst φ p Γ ≤ M₀` (the PDF says *"where $K$ and $\alpha$ are positive constants depending only on $M_\Gamma$ and $p$"*). Note that `theoremA`, `theoremB`, `lemma1_pointwise`, `lemma1_grad`, and `lemma7` do encode their uniformity claims; `lemma5`'s non-uniformity in `Γ` is harmless for the paper's proof (especially with repaired Lemma 6) but should be noted in `N-18`.
5. **`lemma8` (`statements.lean` lines 185–188):** Includes `hΓ : IsClosed Γ`. This faithfully reflects the PDF's blanket convention (p. 254 uniformly separated $\implies$ closed, p. 255 closed set $\Gamma$ in $W(\Gamma,\phi)$) and Theorem 3, though `lemma8` actually holds even without `IsClosed Γ` (since `IsSampling φ ∞ Γ ↔ IsSampling φ ∞ (closure Γ)` by continuity of entire functions). Undocumented in `N-22`.

#### m-02 [MINOR] — Additional printed-PDF gaps & typos missed by `NOTEBOOK.md`
1. **p. 251 (line 9, `p-05.png`):** Still prints *"yields the order 2 condition"* even though P-03 updated pp. 250–251 to *"of order at most 2"*.
2. **p. 251 (Theorem A, `p-05.png`):** Prints $m \le \Delta\phi \le M$, omitting $0 <$.
3. **p. 253 (eq. (3.4) and $p=\infty$ display, `p-07.png`):** Omit the proviso $f(\gamma_n) \ne 0$ (required for $p = 1$ and $p = \infty$ since $\nabla(|f|e^{-\phi})$ does not exist at simple zeros of $f$).
4. **p. 254 (§4, line 14, `p-08.png`):** *"for some polynomial $q(z,\zeta)$ of degree 2 in $z$"* should be *"of degree at most 2 in $z$"* (e.g., $q(z,0) = 0$ has degree $0$).
5. **p. 256 (Lemma 3 proof, line 2, `p-10.png`):** Prints $\|u|\beta'\|_{\phi_{a_j,p}}$ (the refuted `P-06`).
6. **p. 256 (Lemma 3 proof, line 4, `p-10.png`):** Prints $\|h|_\beta\|$ with $\beta$ as a subscript of $|$ (in addition to $\beta$ vs $\beta'$ noted in `N-11.2`).
7. **p. 256 (Lemma 3 proof, line 8, `p-10.png`):** *"$\Lambda$ is a sampling sequence for $\mathcal{F}^\infty_\psi$ if the restriction operator..."* writes *"if"* instead of *"if and only if"*.
8. **p. 256 (Theorem 3, `p-10.png`):** *"$\Lambda$ is set of uniqueness"* (missing article *"a"*).
9. **pp. 257–258 (Lemma 4 proof, `p-11.png`–`p-12.png`):**
   - Sesquilinearity convention switches from conjugate-linear in the 1st argument on p. 257 line 6 ($\langle k(w,s), f(w)\rangle = f(s)e^{-\phi(s)}$) to linear in the 1st argument on p. 257 line 18 ($\operatorname{tr}(T) = \sum \langle T(k(w,i)), P_I k^*(w,i)\rangle$); harmless since $T$ is self-adjoint so $\operatorname{tr}(T) \in \mathbb{R}$.
   - In `N-14.2`, dropping $P_I$ in $|\langle P_S k_i - k_i, k^*_i\rangle|$ makes that intermediate inequality potentially false (not merely sloppy), though the subsequent Cauchy–Schwarz bound $\le \|P_S k_i - k_i\| \|k^*_i\|$ remains valid.
   - On pp. 257–258, $\|P_S k_i - k_i\| \le \varepsilon$ yields $(1 - C\varepsilon)\#\{I\cap D(z,R)\}$ with $C = \sup_i \|k^*_i\|$, not $(1-\varepsilon)$ directly; also the uniform bound $\|\widetilde{k}(\cdot,s)\| \lesssim 1$ is used without justification.
10. **p. 259 (Prop 4, `N-17.1`):** Counterexamples for $p = \infty$ exist even among *countable sequences of distinct points* (not just $\Gamma = \mathbb{C}$), e.g., a separated sampling sequence union clusters of $n$ points inside $D(z_n, 1/n)$.
11. **p. 260 (Lemma 5 proof, line 2 & display, `p-14.png`):** Claims interpolation constant for $\mathcal{F}^\infty_{\phi+\varepsilon|z|^2}$ is bounded by $M_\Gamma/\varepsilon^2$ (drops the Lemma 1 / separation multiplicative constant, and the true sharp exponent is $1/\varepsilon$, not $1/\varepsilon^2$).
12. **p. 261 (Lemma 6 proof, display 1, `p-15.png`):** Using eq. (3.4) (evaluated only at $\gamma_n$) to bound $\sum \big||f(\gamma_n)|^p e^{-p\phi(\gamma_n)} - |f(\gamma_n')|^p e^{-p\phi(\gamma_n')}\big|$ actually requires a local supremum gradient bound along the segment $[\gamma_n, \gamma_n']$ (via local $L^p$ Lemma 1 on $D(\gamma_n,1)$). Also on p. 263 (`p-17.png`), points are moved by $\delta$ despite Lemma 6's hypothesis $|\gamma_n - \gamma_n'| < \delta^p$.
13. **p. 262 (Lemma 6 proof, line 1, `p-16.png`):** *"we obtain a sequence $\{f_n\}$ such the function"* (missing *"that"*).
14. **p. 264 (Lemma 8 statement, `p-18.png`):** Misspelling *"sufficently"* (for *"sufficiently"*).
15. **p. 265 (§8, line 8, `p-19.png`):** Stray space before period in *"as in [13] ."*.
16. **p. 265 (§8, `N-24`):** For $0 < p < 1$, Proposition 4, Corollary 2, and §7 also fail as written (via their dependence on Lemma 3), and Lemma 6's proof fails via both (3.4) and lack of the triangle inequality.

#### m-03 [MINOR] — Additional TeX (`kseip11.tex`) vs PDF editorial differences missed in `P-01..P-09`
1. **p. 253 (Prop 1 proof, TeX line 455 vs `p-07.png`):** TeX *"neigborhood"* $\to$ PDF fixes to *"neighborhood"*.
2. **p. 258 (Lemma 4 / Cor 1, TeX lines 709, 727, 729 vs `p-12.png`):** TeX *"holds"* $\to$ PDF *"holds:"*; TeX *"We obtain now"* $\to$ PDF *"We now obtain"*; TeX *"we will give"* $\to$ PDF *"we shall give"*.
3. **p. 260 (§6, TeX lines 846, 871 vs `p-14.png`):** TeX *"and moreover"* $\to$ PDF *"and, moreover,"* (twice).
4. **p. 262 (§6, TeX line 1009 vs `p-16.png`):** TeX *"By Lemma 5 and 6"* $\to$ PDF fixes to *"By Lemmas 5 and 6"*.
5. **p. 265 (Ref [8], TeX line 1177 vs `p-19.png`):** TeX *"B Ya. Levin"* $\to$ PDF fixes to *"B. Ya. Levin"*.
6. **p. 265 (Ref [10], TeX line 1191 vs `p-19.png`):** TeX *"$A_p$"* $\to$ PDF *"$(A_p)$"* and adds volume **13** (in addition to `361–376` noted in `P-09`).
7. **p. 266 (`p-20.png`):** PDF adds *"(Received January 14, 1998 and in revised form May 17, 1998)"*.

---

## 2. Entry-by-Entry Verification of `NOTEBOOK.md`

### Section 1: `P-01` through `P-09` (TeX vs Printed PDF)

| ID | Verdict | Verification Notes (PDF Page Checked) |
|---|---|---|
| **P-01** | **CONFIRMED** | TeX lines 147–148 end of §1 vs PDF p. 265 (`p-19.png`) after §8 before References. |
| **P-02** | **CONFIRMED** | TeX `(1)`–`(6)` (right-tagged) vs PDF `(2.1)`, `(3.1)`–`(3.4)`, `(6.1)` (left-tagged) on pp. 248, 252, 253, 262 (`p-02`, `p-06`, `p-07`, `p-16`). |
| **P-03** | **CONFIRMED** | TeX line 291 *"of order 2"* vs PDF pp. 250–251 (`p-04`, `p-05`) *"of order at most 2"*. (Note: p. 251 line 9 still says *"the order 2 condition"*.) |
| **P-04** | **CONFIRMED** | TeX line 736 *"for $\mathcal{F}^2_\phi$. Then"* vs PDF p. 258 (`p-12.png`) *"for $\mathcal{F}^2_\phi$, then"*. |
| **P-05** | **CONFIRMED** | TeX line 864 `$\g\ne\g_m)$` vs PDF p. 260 (`p-14.png`) `$\gamma \ne \gamma_m,$`. |
| **P-06** | **REFUTED** | **See Major M-01.** 3× zoom of PDF p. 256 (`p-10.png`, line 2) confirms the PDF **still prints** `_{\phi_{a_j,p}}` (scriptscript `,p` attached to $a_j$), unlike `_{\phi_{a_j},p}` on lines 4–5. |
| **P-07** | **CONFIRMED** | PDF p. 263 (`p-17.png`) clearly prints stray period in *"such that ."*; TeX line 1069 does not. |
| **P-08** | **CONFIRMED** | TeX line 1136 *"both Theorem 1 and 2"* vs PDF p. 265 (`p-19.png`) *"both Theorems 1 and 2"*. |
| **P-09** | **CONFIRMED** | PDF p. 265 (`p-19.png`): `[1]` has *"On interpolation and sampling in Hilbert spaces of analytic functions"* (still prints `109–120`); `[10]` has `13 (1997), 361–376` (and `$(A_p)$`). |

### Sections 2–3: `N-01` through `N-24` (Using Section 3 IDs; see Major M-02 for Section 2 table mismatch)

| ID | Verdict | Verification Notes (PDF Page & Math Check) |
|---|---|---|
| **N-01** | **CONFIRMED** | PDF p. 248 (`p-02.png`), eq. (2.1): distributional Riesz measure interpretation and automatic $C^{1,\alpha}$ regularity verified. |
| **N-02** | **CONFIRMED** | PDF pp. 249–250 (`p-03`, `p-04`): covering + Riesz–Jensen argument, $\sigma(D(z_1,R)\triangle D(z_2,R)) \le 4R|z_1-z_2|$, Lipschitz constant $4M/(\pi R)$, and smooth radial mollifier bound $0 \le \psi - \phi \le M$ all verified. (Note minor m-01.1 on continuity of general weights.) |
| **N-03** | **CONFIRMED** | PDF p. 249 (`p-03.png`) verbatim prints *"are easy consequences"*. Verified that sufficiency for all $1 \le p \le \infty$ follows from $p = 2$ alone (Lemma 5 for interpolation; Gaussian-factor trick $|f(z)|^2 e^{-2\phi(z)} \lesssim \sum_{\gamma\in\Gamma'} |f(\gamma)|^2 e^{-2\phi(\gamma)} e^{-2\varepsilon|z-\gamma|^2}$ for sampling). |
| **N-04** | **CONFIRMED** | PDF pp. 252–253 (`p-06`, `p-07`): all 6 items verified — $0 < r < 1$ counterexample $f(z)=z, \phi(z)=|z|^2$; missing factor $2$ in $|\nabla g| = 2|\partial_z g|$; missing $e^{\phi(z)}$ and boundary circle $|w-z|=1$ in Cauchy inequality; $\partial u/\partial w$ and missing parens in (3.2); $p = \infty$ omission; local $L^p$ norm needed for (3.4). |
| **N-05** | **CONFIRMED** | PDF p. 251 (`p-05.png`), Theorem B verbatim prints non-calligraphic $f \in F^2_\phi$. |
| **N-06** | **CONFIRMED** | PDF p. 251 (`p-05.png`) Theorem A & p. 255 (`p-09.png`) Lemma 3: $T_{a_j}$ isometry commuting with $\bar\partial$ gives uniformity in $j$. |
| **N-07** | **CONFIRMED** | PDF p. 253 (`p-07.png`), Prop 1 proof: verbatim quote confirmed; 1-point interpolation does not give uniformity in $z$; normalized Bergman kernel $f_z(w) = (K(w,z)/K(z,z))e^{\phi(z)}$ with Theorem B + $K(z,z) \gtrsim e^{2\phi(z)}$ works uniformly for all $1 \le p \le \infty$. |
| **N-08** | **CONFIRMED** | PDF pp. 253–254 (`p-07`, `p-08`): Lemma 2 is indeed absent; Prop 2 proof is omitted and requires Prop 1 + fixed-overlap decomposition; OMT on graph-norm Banach space $X = \{f \in \mathcal{F}^p_\phi : f|\Gamma \in \ell^p_\phi(\Gamma)\}$ avoids circularity; Prop 3 prints strict $\|f\|_{\phi,p} < M_\Gamma$. |
| **N-09** | **CONFIRMED** | PDF pp. 254–255 (`p-08`, `p-09`): $\phi_\zeta$ uses $\Delta\phi(w-\zeta)$ and $(T_\zeta f)(z) = e^{q(z,\zeta)} f(z-\zeta)$, which maps $\Gamma$ to $\Gamma + \zeta$, not $\Gamma - \zeta$. Switching to $\Delta\phi(w+\zeta)$ and $f(z+\zeta)$ fixes §§4–7. Also confirmed $\Delta\phi < M$ slip on p. 254. |
| **N-10** | **CONFIRMED** | PDF p. 255 (`p-09.png`) verbatim prints `[Q, R,]`. Closedness of $\Lambda$ in $W(\Gamma,\phi)$ ensures unique compactwise limit. |
| **N-11** | **CONFIRMED** | PDF pp. 255–256 (`p-09`, `p-10`): all 5 items verified — missing exponent $p$ in $\lesssim \varepsilon$ on p. 256 line 2; $\|h|_\beta\|$ should be $\|h|\beta'\|$; $R, R^*, R^{**}$ reversed on p. 256 lines 7–13; $R-1$ vs $R-3$ for $p = \infty$; Hahn–Banach + $f_R = P_\psi(1_{D(0,R)} f)$ simplification independently verified and airtight. (Add refuted P-06 here.) |
| **N-12** | **CONFIRMED** | PDF p. 256 (`p-10.png`), Theorem 3: $\Leftarrow$ only cites Beurling [2] p. 345; Montel argument and Prop 2 + Lemma 3 for $\Rightarrow$ verified. |
| **N-13** | **CONFIRMED** | PDF p. 257 (`p-11.png`), Lemma 4: $\|k(\cdot,i)\| \simeq 1$ requires $K(i,i) \gtrsim e^{2\phi(i)}$; direct biorthogonal construction $k^*_i = (R_I|_H)^{-1}(e^{\phi(i)}\delta_i)$ with $\|k^*_i\| \le M_I$ verified. |
| **N-14** | **CONFIRMED** | PDF p. 257 (`p-11.png`), Lemma 4: prints $\operatorname{rank} W_S$ instead of $\dim W_S$ and omits $0 \le T \le I$ self-adjointness; drops $P_I$ in $|\langle P_S k_i - k_i, k^*_i\rangle|$ (see also m-02.9). |
| **N-15** | **CONFIRMED** | PDF p. 258 (`p-12.png`), Lemma 4: second $\le$ drops Theorem B and $\|\widetilde{k}\| \lesssim 1$ constants; $\varepsilon$ clashes between target tolerance and Theorem B decay rate. |
| **N-16** | **CONFIRMED** | PDF p. 258 (`p-12.png`), Corollary 1 proof: all swaps verified verbatim (`D^-_\phi(\Lambda) < 2/\pi`, Theorem 2b, $D^-_\phi(\Gamma) \ge D^+_\phi(\Lambda)$ in sampling case; Theorem 2a / *"interpolating"* / $D^+_\phi(\Lambda) < 2/\pi$ completely backwards in interpolating case). |
| **N-17** | **CONFIRMED** | PDF pp. 258–259 (`p-12`, `p-13`), Prop 4: all 5 items verified — hidden finite-union-of-separated-sequences hypothesis (and $\Gamma = \{|z|\ge 1\}$ sharp-constant $e$ counterexample independently checked); stray *"for every $\varepsilon > 0$ and"* on p. 259 line 2; measurability of $z \mapsto g(z,\gamma)$; typo *"($\Lambda,\psi$) is also a sampling sequence"* and $0 < \varepsilon < m$; identity $(\phi - \varepsilon|z|^2)_\zeta = \phi_\zeta - \varepsilon|z|^2$ verified by explicit integral $(|w|^2)_0(z) = |z|^2$. (Recommend re-typing `E/G/T`.) |
| **N-18** | **PARTIALLY REFUTED** | **See Major M-03.** Items 2, 3, 4 are **CONFIRMED** (PDF p. 260 `b_m \le`, omitted Lemma 1 constant; p. 261 dropped $M_\Gamma^p$; direct linear operator gives $\alpha = 1$ for all $1 \le p' \le \infty$, $0 < \varepsilon \le 1$). Item 1 (and Sec. 2 table line 56) is **partially false**: $M_\Gamma \ge 1$ fails for $1 \le p < \infty$, where $M_\Gamma(\phi+\varepsilon|z|^2) \asymp \varepsilon^{-1/p} \to 0$ as $\varepsilon \to \infty$ (and for $p = 1$, $K/\varepsilon$ holds for all $\varepsilon > 0$); Lemma 5's statement genuinely fails as $\varepsilon \to \infty$ for $p = \infty$ (and for $\alpha > 1/p$ when $1 < p < \infty$), and its printed proof fails for all $1 \le p \le \infty$. Also re-type `E/G/T/S` and fix Sec. 2 ID (`N-19` $\to$ `N-18`). |
| **N-19** | **CONFIRMED** | PDF pp. 261–262 (`p-15`, `p-16`), Lemma 6 & §6: all 4 items independently verified — mixing of terms in $f_1(\gamma_k') = \sum_n \lambda_n g_n(\gamma_k')$; catastrophic conflict $\delta < \varepsilon^\alpha/K \to 0$ with $\varepsilon = 1/R^2$; dropped constant in $1 - \delta M_\Gamma$ and typo $M_\gamma$ on p. 262; repaired nonlinear complex-derivative perturbation proof in $\mathcal{F}^p_\phi$ verified completely airtight for all $1 \le p \le \infty$. (See Major M-04 for missed $p = \infty$ gap in printed Lemma 6, and M-02 for Sec. 2 ID.) |
| **N-20** | **CONFIRMED*** | PDF p. 262 (`p-16.png`), Lemma 7: items 2, 3, 4 **CONFIRMED** (incomplete proof constructing only peak function $f$; typos `a` for $\gamma$ and missing factor $p$ in $e^{-\varepsilon|z-a|^2}$ which fails for $p > 2e$; uniform peak function $g$). Item 1 holds for $p = \infty$ and for $\alpha > 1/p$ (caveat as in M-03). (See M-04 for missed $p = \infty$ proof gap, and M-02 for Sec. 2 ID.) |
| **N-21** | **CONFIRMED** | PDF pp. 262–264 (`p-16`–`p-18`), §6 Jensen & convolution: all 3 items independently verified — Case 1 missing $+\log R$; p. 263 line 16 prints $f \in \mathcal{F}^2_\psi$; convolution derivation yields $\frac{n(z_0, R-r)}{R^2} \le \frac{2}{\pi}\left(1 + \frac{4}{r^2-4}\right)\frac{\int_{D(z_0,R+r)}\Delta\phi}{R^2} - \frac{2\tau}{r^2-4}$, where the extra error reaches $\frac{8M}{r^2-4}$, so $\tau > 4M$ (not merely $\tau > 0$) is genuinely required. (See M-02 for Sec. 2 ID.) |
| **N-22** | **CONFIRMED** | PDF p. 264 (`p-18.png`), Lemma 8: missing Fock shift factor $e^{-\varepsilon_j(2\bar z_j z + |z_j|^2)}$ verified with exact sign under the N-09 translation convention. (See M-02 for Sec. 2 ID and m-02.14 for *"sufficently"*.) |
| **N-23** | **CONFIRMED** | PDF p. 264 (`p-18.png`), §7 point removal: all 3 gaps verified (closedness of $Y + \mathbb{C}e_{\gamma_0}$, zero multiplicity $k$ in $(z-\gamma_0)/(z-\gamma_1)^k f(z)$, and $\#\Lambda \ge 3$ from $D^-_\psi(\Lambda) \ge 2/\pi > 0$). |
| **N-24** | **CONFIRMED** | PDF p. 265 (`p-19.png`), §8: verified that Lemma 1 / (3.4) fail for $0 < p < 1$, and additionally Prop 4, Cor 2, Lemma 6, and §7 fail as written (see m-02.16). |

---

## 3. Tau Ceti `correctness` Rubric Audit

### 3.1 `BeurlingDensity/Defs.lean`
Every definition was audited for non-vacuity, edge cases ($\Gamma = \emptyset$, uncountable $\Gamma$, $p = \infty$, $0 \cdot \infty$, division by $0$), and exact faithfulness to the PDF:
- **`dbar`, `paperLap`, `IsWeakDbarSol`:** Verified against Mathlib's [`Laplacian.laplacian`](file:///home/quim/cloud/papers/Lean/MR1655834/.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Laplacian.lean#L138-L175), which computes $+\sum_i D^2 f(e_i, e_i) = f_{xx} + f_{yy}$ (positive sign), so `paperLap (‖·‖^2) = 1` and the integration-by-parts signs in `IsWeakDbarSol` and `IsSubharmonicWeight` are exact.
- **`IsSubharmonicWeight`, `IsBoundedLapWeight`:** Faithfully model distributional $0 < m \le \Delta\phi \le M$. Requiring `Continuous φ` loses zero generality for `IsBoundedLapWeight` ($\phi \in C^{1,\alpha}$ automatically).
- **`IsGenSubharmonicWeight`:** Faithful to pp. 249–250 (with `if ζ = z then ∞` properly avoiding `Real.log 0 = 0` and enforcing $\mu\{z\}=0$), aside from inheriting `Continuous φ` (Minor m-01.1).
- **`fockNorm`, `MemFock`, `MemFockZero`, `seqNorm`, `IsSampling`, `IsSamplingZero`, `IsInterpolating`, `interpConst`, `IsLinearInterpolatingWith`, `IsUniquenessSet`:** All faithful, properly `ℝ≥0∞`-valued, well-behaved for $\Gamma = \emptyset$ and uncountable $\Gamma$. `IsLinearInterpolatingWith` properly enforces `a|Γ = b|Γ → L a = L b`. `IsSampling` requires `0 < C` avoiding $0 \cdot \infty$ degeneracy.
- **`IsSeparated`, `IsFiniteUnionSeparated`, `densityQuot`, `lowerDensity`, `upperDensity`, `criticalDensity`:** All exact matches to p. 249. Modeling sequences of distinct points as `Γ : Set ℂ` introduces zero pathologies even for uncountable `Γ`.
- **`IsBergmanKernel`:** Exact match to Theorem B (p. 251).
- **`phiKernel`, `translateMeasure`, `phiTrans`:** Checked pushforward sign: `Measure.map (fun w ↦ w - ζ) μ` integrates `f(w)` against $\Delta\phi(w + \zeta)\,d\sigma(w)$, implementing the N-09 sign fix cleanly.
- **`frechetDist`, `TendstoCompactwise`, `WeakLimitSet`:** Exact match to Beurling compactwise convergence on p. 255 (with `WeakLimitSet` omitting the redundant uniform $\Delta\phi_{a_j} \to \Delta\psi$ condition; see Minor m-01.2).

### 3.2 `comparator/statements.lean`
All 21 declarations were checked against the authoritative PDF:
- **Exact matches (no divergence):** `theorem1`, `theorem1_top`, `theorem2`, `prop1`, `prop2`, `prop3`, `lemma3`, `lemma4`, `corollary1_sampling`, `corollary1_interp`, `corollary2`.
- **Deliberate strengthenings (faithful & documented):**
  - `theoremA`, `theoremB`, `lemma1_pointwise`: make constants explicitly uniform in $(m, M)$ or $M$ (`N-06`).
  - `prop4`: explicitly adds `IsFiniteUnionSeparated Γ` (necessary for $p = \infty$, weaker than p. 254's blanket `IsSeparated Γ`) and explicit range $0 < \varepsilon < m$ (`N-17`).
  - `lemma6`: drops the unnecessary linear-interpolating hypothesis, works directly in $\mathcal{F}^p_\phi$ for all $1 \le p \le \infty$ with $|\gamma - e(\gamma)| < \delta$, proves injectivity, and repairs the broken constant (`N-19`).
  - `lemma1_grad_false_of_lt_one`: formalizes the N-04.1 counterexample to Lemma 1 for $0 < r < 1$.
- **Deliberate errata corrections (faithful & documented):**
  - `lemma1_grad`: restricts to $1 \le r$ (`N-04.1`); also assumes `ContDiff ℝ 2 φ` (Minor m-01.3).
  - `lemma5`: restricts to $0 < \varepsilon \le 1$ and strengthens to all $1 \le p' \le \infty$ with explicit exponent $\alpha = 1$ (`N-18`; non-uniformity of $K$ in $\Gamma$ noted in Minor m-01.4).
  - `lemma7`: restricts to $0 < \varepsilon \le 1$ with explicit exponent $\alpha = 3/2$ (`N-20`), keeping $K$ uniform in $\gamma, \varepsilon$.
- **Closedness hypotheses matching §§4–7 convention:**
  - `theorem3`: takes `hΓ : IsClosed Γ` (matches p. 255 definition of $W(\Gamma,\phi)$).
  - `lemma8`: takes `hΓ : IsClosed Γ` (matches p. 254–255 convention; Minor m-01.5).
- **§2 remark:**
  - `general_weight_reduction`: faithful up to `Continuous φ` in `IsGenSubharmonicWeight` (Minor m-01.1).
- **Completeness:** Every numbered/named Theorem, Lemma, Proposition, and Corollary in the printed PDF (note Lemma 2 does not exist in the paper) is present in `comparator/statements.lean`.
