# Formalization Notebook

**Source (authoritative):** J. Ortega-Cerdà and K. Seip, *Beurling-type density theorems for
weighted $L^p$ spaces of entire functions*, Journal d'Analyse Mathématique **75** (1998),
247–266, doi:10.1007/BF02788702, MR1655834 (`literature/BF02788702.pdf`, gitignored).
Page references ("p. 254") use the journal pagination.

**Preliminary TeX copy:** `literature/kseip11.tex` (gitignored), an AMS-TeX preprint used as the
base for the corrected versions in `fixed/` (gitignored). Differences between `kseip11.tex` and
the authoritative printed PDF are recorded in Section 1 below.

**Entry types:**
- **E**: erratum (false or broken as printed);
- **G**: gap or unstated hypothesis / implicit step;
- **T**: typo;
- **S**: simplification found during formalization;
- **D**: formalization divergence (if any).

---

## 1. Differences between the preliminary TeX (`kseip11.tex`) and the authoritative PDF

All mathematical formulas and arguments coincide between `kseip11.tex` and `BF02788702.pdf`. The
editorial differences found by page-by-page visual inspection are:

- **P-01 (Acknowledgement placement):** In `kseip11.tex` (lines 147–148) the Acknowledgement sits
  at the end of §1; in the PDF (p. 265) it is placed after §8, before References.
- **P-02 (Equation tags):** `kseip11.tex` numbers displays `(1)`–`(6)`; the PDF uses section-based
  tags `(2.1)`, `(3.1)`, `(3.2)`, `(3.3)`, `(3.4)`, `(6.1)`.
- **P-03 (§3, TeX line 291 vs PDF pp. 250–251):** TeX writes "of order 2"; the PDF corrects this
  to "of order at most 2".
- **P-04 (§5 Corollary 1, TeX line 736 vs PDF p. 258):** TeX has a stray period
  (`for \F^2_\phi. Then`); the PDF has a comma.
- **P-05 (§6 Lemma 5 proof, TeX line 864 vs PDF p. 260):** TeX has a stray closing parenthesis
  (`\g \ne \g_m)`); the PDF fixes it to `\g \ne \g_m,`.
- **P-06 (§6, PDF p. 263 vs TeX line 1069):** The PDF has a stray period in `such that .`; TeX
  does not.
- **P-07 (§8, TeX line 1136 vs PDF p. 265):** TeX writes `both Theorem 1 and 2`; the PDF writes
  `both Theorems 1 and 2`.
- **P-08 (References):** `[1]` title is copy-edited to *On interpolation and sampling in Hilbert
  spaces of analytic functions* in the PDF (both print pages `109–120`, though the actual journal
  pagination of Crelle 464 is `109–128`); `[8]` fixes `B Ya. Levin` to `B. Ya. Levin`; `[10]` has
  `\toappear` and `$A_p$` in TeX versus `13 (1997), 361–376` and `$(A_p)$` in the PDF.
- **P-09 (Additional minor copy-edits TeX → PDF):** TeX lines 709/727/729 `holds` / `We obtain now` / `we will give` → PDF p. 258
  `holds:` / `We now obtain` / `we shall give`; TeX lines 846/871 `and moreover` → PDF p. 260
  `and, moreover,` (twice); TeX line 1009 `By Lemma 5 and 6` → PDF p. 262 `By Lemmas 5 and 6`;
  PDF p. 266 adds `(Received January 14, 1998 and in revised form May 17, 1998)`. *(Note: visual
  inspection at 3× zoom of PDF p. 256 line 2 confirms the subscript typo `_{\phi_{a_j,p}}` is
  still present in the printed PDF; it is recorded under N-11 below.)*

  *(Correction: an earlier version of this entry listed "neigborhood → neighborhood" (TeX line 455,
  p. 253); a 400-dpi render shows that the print still reads "neigborhood", so it is a misprint of the
  print, corrected only in `fixed/paper.tex`.)*
- **P-10 (Further print copy-edits, found while building `fixed/original.tex`):** left running head
  "J. Ortega-Cerdà and K. Seip"; no keywords or subject classification in the print; "Department of
  Mathematical Sciences" in Seip's address (p. 266); reference styles of [2], [6], [11], [12], [14];
  punctuation: "(see [12, 13, 9]) all rest" (p. 247), "Moreover, the first and second condition"
  (p. 250), "1, |z| ≥ 1," in both definitions of Ω (pp. 251, 254), "i.e., for any" (p. 251),
  "Moreover, the dual" (p. 252), "instead of 𝓕^∞_ψ is at the beginning" (p. 256), "and, for any b_m"
  (p. 260), "Take, for instance," (p. 263), "small ε > 0, Γ is sampling" (p. 264). P-02 also covers
  the hand-written references "(1)", "(4)", "(5)" and `\thetag{1}` (twice, e.g. "a priori
  assumption (2.1)", p. 250). Details: `fixed/CHANGES.md`.

---

## 2. Main errata at a glance

| ID | Type | Location | Summary |
|---|---|---|---|
| N-04 | E | §3, Lemma 1 (p. 252) | Gradient bound `|∇(|f|^r e^{-rφ})| ≲ ‖f‖^r` is **false** for `0 < r < 1` (blows up near simple zeros of `f`, e.g. `f(z) = z`); requires `r ≥ 1`. |
| N-09 | E | §4 (pp. 254–255) | **Sign error** between `φ_ζ` (defined with `Δφ(w - ζ)`), `T_ζ f(z) = e^{q(z,ζ)} f(z - ζ)`, and `Γ - ζ`: `T_ζ` sends `Γ` to `Γ + ζ`, not `Γ - ζ`. Fix: use `Δφ(w + ζ)` and `f(z + ζ)` so `Γ - ζ` works throughout §§4–7. |
| N-11 | E | §4, Lemma 3 (p. 256) | Missing exponent `p` in `≲ ε` (`ε^p`); in the `p = ∞` duality paragraph, `R`, `R*` and `R**` are reversed (`R : 𝓕^∞ → ℓ^∞` is the double adjoint of `R_0 : 𝓕^{∞,0} → ℓ^{∞,0}`, and `R* : ℓ^1 → 𝓕^1` is the pre-adjoint of `R`). |
| N-16 | E | §5, Corollary 1 (p. 258) | Three citation/label swaps in the proof: cites Theorem 2b and `D⁻ < 2/π` instead of Theorem 2a and `D⁺ < 2/π` in the sampling case, and cites Theorem 2a ("interpolating") instead of Theorem 2b ("sampling", `D⁻ > 2/π`) in the interpolating case. |
| N-17 | E/G | §5, Prop 4 (pp. 258–259) | False for `p = ∞` without assuming `Γ` is a finite union of uniformly separated sequences (and `c_0(Γ)^* = ℓ^1(Γ)` requires local finiteness); also requires `0 < ε < m` and eliminates measurability of Hahn–Banach `g(z, γ)` before Tonelli. |
| N-18 | E | §6, Lemma 5 (p. 260) | The bound `K / ε^α` fails as `ε → ∞` for `p = ∞` (where `M_Γ ≥ 1`) and for `α > 1/p` when `1 < p < ∞` (since `M_Γ(φ + ε|z|²) ≍ ε^{-1/p}`), and the printed two-step proof fails as `ε → ∞` for all `1 ≤ p ≤ ∞`; holds for `0 < ε ≤ 1` (or `K(1 + ε^{-α})`). Same for Lemma 7 (N-20). |
| N-19 | E | §6, Lemma 6 (pp. 261–262) | **Fatal gap in the printed proof**: choosing unimodular `λ_n` so `f_1 = ∑ λ_n g_n` matches the phase of `a'_n` at `γ'_n` does not work because `f_1(γ'_k) = ∑_n λ_n g_n(γ'_k)` mixes all terms; `δ^p`-closeness is undefined for `p = ∞`. Moreover, combining Lemma 5 (`M_Γ(ε) = K/ε^α`) with Lemma 6 (`δ M_Γ(ε) < 1`) forces `δ < ε^α / K → 0` as `ε → 0`, breaking §6's choice `ε = 1/R²` with fixed `δ`. **Fix & simplification**: working with the complex local derivative of `f e^{-h_n}` (from Lemma 1) proves Lemma 6 **directly for any (nonlinear) interpolating sequence** in `𝓕^p_φ` (`1 ≤ p ≤ ∞`) with `|γ_n - γ'_n| < δ` (no linearity needed and no `ε` needed), fixing both Lemma 6 and §6 simultaneously. |
| N-20 | E/G | §6, Lemma 7 (p. 262) | Bound `K / ε^α` fails as `ε → ∞` (for `p = ∞` and `α > 1/p`), proof only constructs a single peak function and omits `p = ∞`, and `|z - a|^p e^{-ε|z - a|²} < ε^{-p/2}` is missing factor `p` in the exponent (false for `p > 2e`). |
| N-21 | E | §6 (pp. 263–264) | In Case 1 (`z ∈ Γ`), `f(z) ≠ 0` so `n(z, s) ≤ n_f(z, s) + 1`, adding `+ log R` to (6.1); more critically, in the final step (pp. 263–264), `τ > 0` alone does not suffice for the convolution because the lower limit `2` on the LHS creates an extra `(4/(r²-4)) (2/π) ∫ Δφ / R² ≈ 8M/(r²-4)` error. Choosing `r` large enough that `τ > 4M` repairs the step completely. |
| N-22 | E | §7, Lemma 8 (p. 264) | The translated function `T_{z_j} f_j` is missing the quadratic Fock shift factor `e^{-ε_j (2 z̄_j z + |z_j|²)}` needed to map `𝓕^∞_{φ + ε_j |z|²}` isometrically to `𝓕^∞_{φ_{z_j} + ε_j |z|²}`. |
| N-24 | E | §8 (p. 265) | Claim that all arguments except Lemma 3 work for `0 < p < 1` is false: Lemma 1 / (3.4) fail for `0 < r < 1`, and Prop 4, Cor 2, Lemma 6, and §7 also fail as written. |
| N-25 | G | §3, corollary of Theorem B (pp. 251–252) | `P_φ f = f` for `f ∈ 𝓕^p_φ`, `p ≠ 2` (in particular `p = ∞`, where `𝓕^∞_φ ⊄ L²_φ`), is not a direct corollary of Theorem B; it needs a cut-off/`∂̄` approximation argument. |

---

## 3. Detailed entries by section

### Section 2 (pp. 248–250)

- **N-01 (G, p. 248, eq. (2.1)):** The paper assumes a subharmonic function `φ` with
  `0 < m ≤ Δφ(z) ≤ M` for all `z ∈ ℂ`. Without assuming `φ ∈ C²`, `Δφ` is a positive Borel
  measure (Riesz measure), and (2.1) means `m dσ ≤ Δφ ≤ M dσ` (equivalently `Δφ = w dσ` with
  `m ≤ w ≤ M` a.e.). Such a `φ` is automatically continuous (in fact `C^{1,α}`).
  - *TeX:* Clarify that `0 < m ≤ Δφ ≤ M` is understood in the sense of distributions (measures).

- **N-02 (G, pp. 249–250, remarks on general weights and Lipschitz regularization):**
  1. For the first remark (positive disc mass + bounded local logarithmic potential), the bound
     `sup_z ∫_{D(z,1)} log(1/|z-ζ|) Δφ(ζ) < ∞` implies `sup_z ∫_{D(z,R)} Δφ < ∞` by covering
     `D(z,R)` with discs of radius `1/2`, and then Riesz–Jensen yields `0 ≤ ψ(z) - φ(z) ≤ C`
     for `ψ(z) = (1/(π R²)) ∫_{D(z,R)} φ dσ`, as well as `D^±_ψ(Γ) = D^±_φ(Γ)`.
  2. For the second remark, `Δψ(z) = (1/(π R²)) ∫_{D(z,R)} Δφ dσ` is uniformly Lipschitz with
     constant `≤ 4M / (π R)` because `σ(D(z_1, R) △ D(z_2, R)) ≤ 4 R |z_1 - z_2|`. Convolving
     with a smooth radial bump `η ∈ C^∞_c(D(0, 1))` even gives `ψ ∈ C^∞(ℂ)` with
     `0 ≤ ψ - φ ≤ M`, `m ≤ Δψ ≤ M`, uniformly Lipschitz `Δψ`, equivalent `𝓕^p` norms, and
     `D^±_ψ = D^±_φ`.
  3. *Formalization note (D):* `IsGenSubharmonicWeight` extends `IsSubharmonicWeight`, which assumes
     `Continuous φ` (bounded local logarithmic potential alone does not force continuity of a general
     subharmonic function; this adds a continuity assumption only to the §2 remark
     `general_weight_reduction` and has zero effect on any main theorem).

- **N-03 (T, p. 249, general `p` sufficiency remark):** The paper writes "the sufficiency for
  general `p` are easy consequences of these special cases" (subject–verb agreement: "is an easy
  consequence"). Also, the sufficiency for ALL `1 ≤ p ≤ ∞` actually follows from the `p = 2` case
  alone (using Lemma 5 for interpolation and the Gaussian-factor trick of Proposition 4 for
  sampling).
  *(Confirmed by the formalization: `theorem2_sufficiency`, `theorem1_sufficiency` and
  `theorem1_top_sufficiency` use only the `p = 2` Theorems 2a/2b of [1]. The sampling lower bound
  for `2 ≤ p < ∞` uses Hölder and for `1 ≤ p < 2` subadditivity of `t ↦ t^{p/2}` applied to the
  pointwise inequality `(|f(z)|e^{-φ(z)})² ≲ ∑_γ |f(γ)|² e^{-2φ(γ)} e^{-2ε|γ-z|²}`.)*

### Section 3 (pp. 250–254)

- **N-04 (E, pp. 252–253, Lemma 1):**
  1. *False for `0 < r < 1`:* Printed: `|∇(|f|^r e^{-rφ})(z)| ≲ ‖f‖^r_{φ,p}` "for all `r > 0`,
     provided `f(z) ≠ 0`." For `φ(z) = |z|²` and `f(z) = z`, `|∇(|z|^r e^{-r|z|²})| ~ r |z|^{r-1} → ∞`
     as `z → 0` whenever `0 < r < 1`. In the proof, the bound `|f(z)|^{r-1} e^{-(r-1)φ(z)} ≲ ‖f‖^{r-1}`
     requires `r ≥ 1`. Fix: restrict to `r ≥ 1`.
  2. *Missing factor `2` in gradient identity (p. 252):* For real `g`, `|∇g| = 2 |∂g/∂z|`, so the
     middle expression `|(r/2)|f|^{r-2} f' f̄ e^{-rφ} - r|f|^r e^{-rφ} ∂φ/∂z|` is `|∂_z(...)| = ½|∇(...)|`
     (missing a factor of `2`; the subsequent `≲` absorbs it).
  3. *Missing factor `e^{φ(z)}` in Cauchy inequality (p. 252):* The display
     `|∂(fe^{-h})/∂w (z)| ≤ (1/2π) ∫_{|w-z|=1} |f(w)| e^{-u(w)} |dw| ≲ ‖f‖_{φ,p}` is missing
     `e^{φ(z)}` on the RHS (since `|φ(w) - φ(z) - u(w)| ≤ K`, `e^{-u(w)} ≲ e^{φ(z) - φ(w)}`).
     Also the Cauchy circle should lie strictly inside the decomposition disc (e.g. decompose on
     `D(z, 2)` and integrate on `|w - z| = 1`, or radius `1/2` in `D(z, 1)`).
  4. *Variable slip in (3.2) (p. 252):* Prints `∂u/∂w` instead of `∂u/∂z` (and `∂φ/∂w` for
     `∂φ/∂z`), and omits parentheses in `|∇|f|^r e^{-rφ}|`.
  5. *`p = ∞` case (p. 252):* The proof of the first inequality assumes `p < ∞`; for `p = ∞` it is
     immediate from the definition of `‖f‖_{φ,∞}`.
  6. *Local `L^p` norm and `f(γ_n) ≠ 0` proviso for (3.4) (p. 253):* To obtain the *summed*
     gradient estimate (3.4) `∑_n |∇(|f|^p e^{-pφ})(γ_n)| ≲ ‖f‖^p_{φ,p}`, one must bound
     `|f(w)| e^{-φ(w)}` on `D(γ_n, 1/2)` by the *local* `L^p` norm on `D(γ_n, 1)` rather than the
     global norm `‖f‖_{φ,p}` used in the proof of Lemma 1. Also, both eq. (3.4) and the $p = \infty$
     display on p. 253 omit the proviso `f(γ_n) ≠ 0` (needed at simple zeros when `p = 1` or
     `p = ∞`).
  7. *Formalization note (D):* `lemma1_grad` assumes `ContDiff ℝ 2 φ` (matching §2's standing
     Lipschitz-`Δφ` assumption, since `Δφ ∈ C^{0,1} ⇒ φ ∈ C^{2,α} ⊂ C^2`), whereas the Lipschitz
     version `lemma1_lipschitz` holds for arbitrary distributional `IsBoundedLapWeight`.

- **N-05 (T, p. 251, §3 & Theorems A, B):** Line 9 still prints "yields the order 2 condition"
  (even though pp. 250–251 were updated to "of order at most 2"); Theorem A writes `m ≤ Δφ ≤ M`
  omitting `0 <`; Theorem B prints `f ∈ F^2_φ` instead of `f ∈ 𝓕^2_φ`.

- **N-06 (G, p. 251, Theorem A uniformity):** In Lemma 3 (p. 255), Theorem A is applied to the
  translated weights `φ_{a_j}` with a constant independent of `j`. Because `T_{a_j}` is an
  isometry from `L^p_φ` to `L^p_{φ_{a_j}}` commuting with `∂̄` (since `e^{q(z, a_j)}` is entire),
  a single constant for `φ` automatically gives the same constant for every `φ_{a_j}`. (In fact,
  our proof of Theorem A via Hörmander + Delin–Berndtsson gives a constant depending only on
  `m, M`.)

- **N-25 (G, pp. 251–252, corollary of Theorem B):** The roster after Theorem B states that
  `P_φ` projects `L^p_φ` onto `𝓕^p_φ` for all `1 ≤ p ≤ ∞` "as a corollary of Theorem B". Theorem B
  (with the Schur test) gives boundedness of `P_φ` on `L^p_φ` and `P_φ(L^p_φ) ⊆ 𝓕^p_φ`, but the
  identity `P_φ f = f` is only the reproducing formula for `f ∈ 𝓕^2_φ`; for `p ≠ 2`, and in
  particular for `p = ∞` (`𝓕^∞_φ ⊄ L^2_φ`), it needs an approximation argument. One that works for
  all `p`: with `χ_R(ζ) = χ(ζ/R)` a cut-off, `χ_R f ∈ L^2_φ` and `u_R = χ_R f - P_φ(χ_R f)` is the
  `L^2_φ`-minimal solution of `∂̄u = f ∂̄χ_R`, whose data live in `R ≤ |ζ| ≤ 2R`; the weighted
  (Delin–Berndtsson / Christ) estimate behind Theorem B gives `u_R(z) → 0` for fixed `z`, while
  `P_φ(χ_R f)(z) → P_φ f(z)` by dominated convergence and Theorem B. *(Formalization: `bergmanProj_projects`,
  `bergmanProj_indicator_approx`, `BergmanAndDbar/ProjectionAux.lean`.)* The duality statements of
  the same roster are not used in the formalization (see N-11.5).

- **N-07 (G, p. 253, Proposition 1 — uniform peak function):** The proof asserts "One can easily
  construct a function such that `‖f‖_{φ,p} < C` (where `C` is independent of `z`) and
  `f(z) = e^{φ(z)}`. This is so because a single point is trivially an interpolating sequence for
  this space (see [1])." Interpolation at one point only gives a constant depending on `z`;
  uniformity in `z` requires either the translation operator `T_z` or the normalized Bergman
  kernel `f_z(w) = (K(w, z) / K(z, z)) e^{φ(z)}` using Theorem B and the uniform lower bound
  `K(z, z) ≳ e^{2φ(z)}` (from Hörmander's `L^2` estimate).

- **N-08 (G, pp. 253–254, Propositions 2 & 3, missing Lemma 2, and non-circular `M_Γ`):**
  1. *Missing Lemma 2:* Numbering skips directly from Lemma 1 (p. 252) to Lemma 3 (p. 255).
  2. *Proposition 2 proof (p. 253):* Omitted in the paper ("is an immediate consequence of that
     inequality"). For `1 ≤ p < ∞`, one must first use Proposition 1 to write `Γ = ⋃_{k=1}^N Γ_k`
     with each `Γ_k` uniformly `η_0`-separated (independent of `δ`), then take a maximal
     `δ`-separated `Γ' ⊂ Γ` and sum the local oscillation error over `D(γ, 1)` for `γ ∈ Γ_k` so
     the disc overlap `O(η_0^{-2})` stays independent of `δ`.
  3. *Non-circular existence of `M_Γ` (p. 254):* Applying the Open Mapping Theorem (paper says
     "closed graph theorem") to `R : 𝓕^p_φ → ℓ^p_φ(Γ)` before Proposition 3 is circular because
     `R(𝓕^p_φ) ⊆ ℓ^p_φ(Γ)` is not yet known for `p < ∞`. Fix: apply OMT to the restriction map on
     the Banach space `X = {f ∈ 𝓕^p_φ : f|Γ ∈ ℓ^p_φ(Γ)}` with graph norm `‖f‖_{φ,p} + ‖f|Γ‖_{φ,p}`.
  4. *Strict vs non-strict inequality and `p = ∞` omission (p. 254):* The definition of `M_Γ` writes
     only `‖f‖^p_{φ,p} ≤ M^p ∑ |a_n|^p e^{-pφ(γ_n)}`, omitting the `p = ∞` case; and the proof of
     Proposition 3 prints strict `‖f‖_{φ,p} < M_Γ` (with `M_Γ` the infimum of valid constants, one
     gets `‖f‖_{φ,p} ≤ M_Γ`, or `< M_Γ + ε`, not `< M_Γ`).

### Section 4 (pp. 254–256)

- **N-09 (E, pp. 254–255, translation sign error):**
  - *Printed:* `φ_ζ` is defined with `Δφ(w - ζ)` (so `Δ_z φ_ζ(z) = Δφ(z - ζ)`), and
    `(T_ζ f)(z) = e^{q(z,ζ)} f(z - ζ)`. Then p. 255 claims: "if `Γ` is sampling for `𝓕^p_φ`, then
    `Γ - ζ` is sampling for `𝓕^p_{φ_ζ}`."
  - *Error:* `|(T_ζ f)(z)| e^{-φ_ζ(z)} = |f(z - ζ)| e^{-φ(z - ζ)}`, so `z - ζ ∈ Γ ↔ z ∈ Γ + ζ`,
    not `Γ - ζ`! Similarly, in Lemma 8 (p. 264) we translate `z_j` to `0`, which requires
    `f_j(z + z_j)` and `Γ - z_j`.
  - *Fix:* Define `φ_ζ` using `Δφ(w + ζ)` (so `Δ_z φ_ζ(z) = Δφ(z + ζ)`) and
    `(T_ζ f)(z) = e^{q(z,ζ)} f(z + ζ)`. Then `Γ - ζ` is right throughout §§4–7.
  - Also minor slips on p. 254: `Δφ < M` instead of `0 < m ≤ Δφ ≤ M`, and "polynomial `q(z, ζ)`
    of degree 2 in `z`" should be "of degree at most 2 in `z`" (e.g. `q(z, 0) = 0`).

- **N-10 (T/D, p. 255, Fréchet distance and `W(Γ, φ)`):** Stray comma in `[Q, R, ]`. In the
  definition of `W(Γ, φ)`, requiring `Λ` to be closed guarantees uniqueness of the compactwise
  limit, and closedness of `W(Γ, φ)` follows from metrizability of compactwise + locally uniform
  convergence via a diagonal sequence. *(Formalization note: `WeakLimitSet` omits the paper's
  extra requirement `Δφ_{a_j} → Δψ` uniformly on compacts, which is automatic by Arzelà–Ascoli
  whenever `Δφ` is uniformly Lipschitz, and dropping it lets Lemma 3 and Theorem 3 apply directly
  to arbitrary distributional `IsBoundedLapWeight`.)*

- **N-11 (E/T/S, pp. 255–256, Lemma 3):**
  1. *`p < ∞` display on p. 256:* Prints `∫_{R-3 < |z| < R+2} |h - u|^p e^{-p φ_{a_j}} dσ ≲ ε`;
     the RHS must be `ε^p` (since the integral is the `p`-th power of the norm).
  2. *`p < ∞` restriction typos on p. 256:* Line 2 prints subscript `_{\phi_{a_j,p}}` instead of
     `_{\phi_{a_j},p}` (present in both TeX and printed PDF); line 4 prints `‖h|_β‖_{φ_{a_j},p} ≲ ε`
     (both `β` set as a subscript of `|` and `β` instead of `β'`): on `β` one already has
     `‖(h - u)|β‖ ≲ ε` from (3.3), and the term needed on `β'` is
     `‖h|β'‖_{φ_{a_j},p} ≤ ‖h|(Γ - a_j)‖_{φ_{a_j},p} ≤ 2ε`. Also need `R > 3` and
     `∫_{|z| ≤ R-1} |f|^p e^{-pψ} ≥ 3/4` so `‖h‖_{φ_{a_j}, p} ≥ 1/2`.
  3. *`p = ∞` adjoint reversal and wording (p. 256):* Line 8 writes "`Λ` is a sampling sequence
     for `𝓕^∞_ψ` if the restriction operator..." ("if" instead of "if and only if"). Printed:
     `R : 𝓕^∞_ψ → ℓ^∞_ψ`, `R* : ℓ^1_ψ → 𝓕^1_ψ`, `R** : 𝓕^{∞,0}_ψ → ℓ^{∞,0}_ψ`. In fact
     `R_0 : 𝓕^{∞,0}_ψ → ℓ^{∞,0}_ψ` has adjoint `R_0* : ℓ^1_ψ → 𝓕^1_ψ` and double adjoint
     `R_0** = R : 𝓕^∞_ψ → ℓ^∞_ψ`.
  4. *`p = ∞` radius `R - 1` vs `R - 3` (p. 256):* Choosing `sup_{|z| > R-1} |f| e^{-ψ} ≤ ε` is
     slightly too small if one repeats the `p < ∞` corona splitting on `R - 3 < |z| < R + 2`.
     However, for `p = ∞` no corona splitting is even needed because `‖u‖_{φ_{a_j}, ∞} ≲ ε`
     directly controls `u` on all of `Γ - a_j`!
  5. *Simplification (S):* The equivalence "`Λ` sampling for `𝓕^∞_ψ` iff sampling for `𝓕^{∞,0}_ψ`"
     needs neither `(𝓕^{∞,0}_ψ)* = 𝓕^1_ψ` nor the double-adjoint closed range theorem: Hahn–Banach
     on `c_0(Λ)` represents `f(z) e^{-ψ(z)} = ∑_{λ ∈ Λ} g(z, λ) f(λ) e^{-ψ(λ)}` for all
     `f ∈ 𝓕^{∞,0}_ψ` with `∑ |g(z, λ)| ≤ C`; applying this to `f_R = P_ψ(1_{D(0,R)} f) ∈ 𝓕^{∞,0}_ψ`
     and letting `R → ∞` by dominated convergence extends the identity to all `f ∈ 𝓕^∞_ψ` with the
     exact same constant `C`.
     *(Formalization note (D): `isSampling_top_iff_zero` is proved for arbitrary `Γ`; the
     representation needs `c_0(Γ)^* = ℓ^1(Γ)`, i.e. local finiteness, which is obtained by first
     passing to a maximal `δ`-separated subset of `Γ` (cf. N-17.1).)*

- **N-12 (G/T, p. 256, Theorem 3):** Typo in statement: "`Λ` is set of uniqueness" (missing
  article "a"). The proof of the `⇐` direction is only cited to Beurling [2], p. 345. It works for
  any closed set `Γ` (without needing uniform separation) via Montel's theorem on `T_{a_j} f_j`. In
  the `⇒` direction, for general closed `Γ`, pass first to a uniformly separated sampling
  subsequence `Γ' ⊆ Γ` (Proposition 2) and apply Lemma 3 to `Γ'`.

### Section 5 (pp. 256–259)

- **N-13 (S/G, p. 257, Lemma 4 — Riesz basis & `‖k(·,i)‖ ≃ 1`):**
  1. The claim `‖k(·, i)‖ ≃ 1` requires the uniform lower bound `K(i, i) ≳ e^{2φ(i)}` (proved via
     Hörmander's `L^2` estimate, same as N-07).
  2. The biorthogonal family `k*_i ∈ H` with `⟨k_j, k*_i⟩ = δ_{ij}` and `‖k*_i‖ ≤ M_I` is obtained
     directly as `(R_I|_H)^{-1}(e^{φ(i)} δ_i)`, without invoking general Riesz-basis theory.

- **N-14 (G/T, p. 257, Lemma 4 — trace inequality):**
  1. Prints `tr(T) ≤ rank W_S` (should be `dim W_S` or `rank P_S`), and omits the reason why
     `tr(T) ≤ rank(T)`: `T = P_I P_S` on `W_I` is self-adjoint with `0 ≤ T ≤ I`, so all its
     eigenvalues lie in `[0, 1]`. Also the sesquilinearity convention switches from conjugate-linear
     in the 1st argument on p. 257 line 6 to linear in the 1st argument on line 18 (harmless since
     `T` is self-adjoint so `tr(T) ∈ ℝ`).
  2. Line 702 drops `P_I` in `|⟨P_S(k(w, i)) - k(w, i), k*(w, i)⟩|`, making that intermediate
     inequality potentially false without `P_I` (though the subsequent Cauchy–Schwarz bound
     `≤ ‖P_S k_i - k_i‖ ‖k*_i‖` remains valid since `‖P_I‖ ≤ 1`). Also `‖P_S k_i - k_i‖ ≤ ε` gives
     `(1 - C ε) #{I ∩ D(z, R)}` with `C = sup_i ‖k*_i‖`, not `(1 - ε)` directly.
  3. *Simplification (S), found in the quality pass:* the trace comparison is a fact about any
     inner product space: if `W_I = span(k_i)` has a biorthogonal family `k*_i` with
     `‖k*_i‖ ≤ M_I`, then `∑_i (1 - M_I ‖k_i - P_S k_i‖) ≤ tr(P_I P_S |_{W_I}) ≤ dim W_S`; no property
     of `𝓕²_φ` is used (`Comparison/TraceAux.lean`).

- **N-15 (T/G, p. 258, Lemma 4 — tail bound):**
  1. The second `≤` in `∑_{|s-i|>ρ} e^{-φ(s)} |k(s,i)| ‖k̃(w,s)‖ ≤ ∑_{|s-i|>ρ} e^{-ε|i-s|}` should
     be `≲` (missing the multiplicative constant from Theorem B and the uniform bound `‖k̃(·,s)‖ ≲ 1`,
     which is used without justification).
  2. Symbol clash: `ε` denotes both the target tolerance in `‖P_S k_i - k_i‖ ≤ ε` and the fixed
     decay rate in Theorem B.

- **N-16 (E, p. 258, Corollary 1 proof):**
  1. Sampling case: prints `D^-_φ(Λ) < 2/π` (should be `D^+_φ(Λ) < 2/π`), cites "Theorem 2b of
     [1]" (should be Theorem 2a of [1]), and writes `D^-_φ(Γ) ≥ D^+_φ(Λ)` (Lemma 4 gives
     `D^-_φ(Γ) ≥ D^-_φ(Λ)`, which equals `D^+_φ(Λ)` here).
  2. Interpolating case: prints "This time we use Theorem 2a of [1] saying that `Λ` is
     interpolating for `𝓕^2_φ` whenever `D^+_φ(Λ) < 2/π`." This is backwards: to bound
     `D^+_φ(Γ)` from above using Lemma 4, `Λ` must be a **sampling** sequence with
     `D^+_φ(Λ) = D^-_φ(Λ) = 2/(π - ε) > 2/π`, constructed using **Theorem 2b of [1]**!
  3. *Simplification (S):* the "easy to check" density of the auxiliary sequence `Λ` (one point
     in each rectangle of mass `c = (π ± ε)/2`) reduces to the two-sided count bound
     `∫_{D(z,R-D_0)} Δφ ≤ c · #(Λ ∩ D(z,R)) ≤ ∫_{D(z,R+D_0)} Δφ`, with `D_0` a bound for the
     diameters of the rectangles; both densities follow from it at once
     (`NonstrictDensity/StripAux.lean`).

- **N-17 (E/G/T, pp. 258–259, Proposition 4):**
  1. *Hidden hypothesis:* For `p = ∞`, Proposition 4 is **false** unless `Γ` is a finite union of
     uniformly separated sequences (e.g. `Γ = ℂ`, or even a countable sequence of distinct points
     obtained by taking a separated sampling sequence union clusters of `n` points inside
     `D(z_n, 1/n)`, is sampling for `𝓕^∞_φ` but not for `𝓕^2_{φ-ε|z|²}` by Proposition 1).
     Moreover, the duality step on p. 259 asserting that `f|Γ ∈ ℓ^{∞,0}_φ(Γ)` for `f ∈ 𝓕^{∞,0}_φ`
     requires `Γ` to be locally finite (otherwise `c_0(Γ)^* = ℓ^1(Γ)` does not apply; for
     `Γ = {z : |z| ≥ 1}` and `φ(z) = |z|²`, no `ℓ^1` sequence on `Γ` attains the sharp constant
     `C = e`). The blanket assumption of p. 254 ("assume all sequences `Γ` are uniformly
     separated") must be stated explicitly.
  2. *Stray text (p. 259, line 773):* "for every `ε > 0` and `f ∈ 𝓕^{∞,0}_φ`" — the clause
     "for every `ε > 0` and" is stray (`ε` does not appear in the representation formula).
  3. *Measurability of `z ↦ g(z, γ)` (p. 259):* Because `g(z, ·)` is chosen pointwise via
     Hahn–Banach, `z ↦ |g(z, γ)|` need not be measurable; bound `|g(z, γ)| ≤ K` *before*
     integrating against `e^{2ε|z|²}` so every integrand is continuous.
  4. *Typo (p. 259):* "`(Λ, ψ)` is also a sampling sequence" should be "`Λ` is also a sampling
     sequence"; also `ε` must satisfy `0 < ε < m` so `Δ(φ - ε|z|²) ≥ m - ε > 0`.
  5. *Implicit identity (p. 259):* Using Theorem 3 on `φ - ε|z|²` relies on the identity
     `(φ - ε|z|²)_ζ(z) = φ_ζ(z) - ε|z|²`, which holds because `(|w|²)_0(z) = |z|²`.

### Section 6 (pp. 259–264)

- **N-18 (E/G/T/S, pp. 260–261, Lemma 5):**
  1. *False for large `ε`:* For `p = ∞`, `M_Γ(φ + ε|z|²) ≥ 1` for every nonempty `Γ`, so `K / ε^α`
     fails as `ε → ∞` for every `α > 0`. For `1 ≤ p < ∞`, testing `φ(z) = |z|²`, `Γ = {0}`,
     `f ≡ a_0` shows `M_Γ(φ + ε|z|²) ≍ ε^{-1/p}` as `ε → ∞`, so `K / ε^α` fails as `ε → ∞` for
     every `α > 1/p` when `1 < p < ∞` (while for `p = 1`, `α = 1` actually holds for all `ε > 0`);
     moreover the printed two-step proof (`M_Γ / ε^2` in Step 1) fails as `ε → ∞` for all
     `1 ≤ p ≤ ∞`. Fix: restrict to `0 < ε ≤ 1` (or write `K (1 + ε^{-α})`).
  2. *Typos & omitted `p = ∞` case (pp. 260–261):* On p. 260, `b_m ≤ e^{φ(γ_m) + ε|γ_m|²}` should
     be `|b_m| ≤ e^{φ(γ_m) + ε|γ_m|²}`; `|f_m(z)| ≤ M_Γ e^{-φ(γ_m)+φ(z)}` and the `M_Γ / ε^2` bound
     omit the Lemma 1 / separation constants; on p. 261, the factor `M_Γ^p` is dropped between lines
     1 and 2 of the displayed inequality, and Step 2 assumes `p < ∞` without noting that Step 1
     already yields a linear operator for `p = ∞`.
  3. *Simplification (S):* The two-step proof (`p → ∞ → p`) is unnecessary: applying Lemma 1
     directly to the Lagrange functions `f_m ∈ 𝓕^p_φ` gives `|f_m(z)| ≲ M_Γ e^{-φ(γ_m)+φ(z)}`,
     and the single linear operator `L(b)(z) = ∑ b_m f_m(z) e^{2ε(γ̄_m z - |γ_m|²)}` works directly
     for ALL `1 ≤ p' ≤ ∞` with explicit exponent `α = 1` (for `0 < ε ≤ 1`). *(Formalization note:
     `lemma5` quantifies `K` for a fixed `Γ`, which suffices for all downstream uses; the uniform
     version is not needed once Lemma 6 is repaired.)*

- **N-19 (E/G/T/S, pp. 261–262, Lemma 6 and its combination with Lemma 5 in §6):**
  1. *Fatal error in the printed proof of Lemma 6:* From
     `∑ | |a'_n|^p - |g(γ'_n)|^p | e^{-pφ(γ'_n)} ≲ δ^p M_Γ^p`, the proof claims one can pick
     `|λ_n| = 1` so `f_1 = ∑ λ_n g_n` satisfies `∑ |a'_n - f_1(γ'_n)|^p e^{-pφ(γ'_n)} ≲ δ^p M_Γ^p`.
     This fails because `f_1(γ'_k) = ∑_n λ_n g_n(γ'_k)` mixes all `g_n`, so choosing `λ_k` does
     not merely rotate `g(γ'_k)`. Also, bounding `∑ ||f(γ_n)|^p e^{-pφ(γ_n)} - |f(γ'_n)|^p e^{-pφ(γ'_n)}|`
     requires a local supremum gradient bound along the segment `[γ_n, γ'_n]`, not merely (3.4)
     evaluated at `γ_n`.
  2. *`p = ∞` gap:* The printed statement defines `Γ'` to be "`δ^p`-close to `Γ` (i.e.
     `|γ_n - γ'_n| < δ^p`)", which is meaningless for `p = ∞`, and the proof treats only `p < ∞`
     (moreover p. 263 later moves points by `δ` despite Lemma 6's `δ^p` hypothesis).
  3. *Fatal gap when combining Lemma 5 and Lemma 6 on pp. 262–263:* Applying Lemma 6 to
     `𝓕^p_{φ + ε|z|²}` (from Lemma 5, whose interpolation constant is `K / ε^α`) requires
     `δ · (K / ε^α) < 1`, forcing `δ < ε^α / K → 0` as `ε → 0`. Then setting `ε = 1/R²` on p. 263
     gives `δ m R ≤ (m/K) R^{1 - 2α} → 0` (since `α ≥ 1`), which fails to dominate `(2K+1) log R`!
  4. *Missing constant & typos:* The bound in the statement (`M_{Γ'} ≤ M_Γ / (1 - δ M_Γ)`) drops the
     implicit constant `C` from `≲`; p. 262 line 1 prints "such the function" (missing "that"); the
     last display prints `M_γ` instead of `M_Γ`.
  5. *Complete fix & simplification (S):* Using the local holomorphic approximation `h_n` on
     `D(γ_n, 2)` (`h_n(γ_n) = 0`, `|φ - φ(γ_n) - Re h_n| ≤ K_0`), Cauchy's estimate on
     `F_n = f e^{-h_n}` gives the **complex** perturbation bound
     `‖(f - f(γ_·) e^{h_·(γ'_·)})|Γ'‖_{φ,p} ≤ C_3 δ ‖f‖_{φ,p}` whenever `|γ_n - γ'_n| < δ`.
     Setting `a_n := a'_n e^{-h_n(γ'_n)}` matches BOTH modulus and phase, so the iterative Neumann
     correction works **directly for any (nonlinear) interpolating sequence `Γ` in `𝓕^p_φ`** (all
     `1 ≤ p ≤ ∞`) with `δ` depending only on `M_Γ, M, p` — NO linearity assumption and NO
     `+ ε|z|²` space enlargement needed! This repairs both Lemma 6 and the entire §6 argument.
  6. *Simplification (S):* the iteration at the end of the proof of Lemma 6 is an abstract
     Neumann-series fact: if every datum of norm `≤ 1` can be interpolated up to an error of norm
     `≤ 1/2` by a function of norm `≤ K_0`, then every datum is interpolated exactly with norm
     `≤ 2K_0` times its norm (`exists_interpolant_of_contraction_step`).

- **N-20 (E/G/T, p. 262, Lemma 7):**
  1. *False for large `ε`:* Like Lemma 5 (N-18.1), `K / ε^α` fails as `ε → ∞` for `p = ∞` and for
     `α > 1/p` when `1 < p < ∞`; restrict to `0 < ε ≤ 1`.
  2. *Incomplete proof & omitted `p = ∞` case:* The proof only constructs the single function `f`
     with `f(γ) = e^{φ(γ)}`, `f|Γ = 0` and only treats `p < ∞` (using eq. (3.3)); deducing that
     `Γ ∪ {γ}` is interpolating for arbitrary data uses Lemma 5 on `Γ` for `ψ = φ + ε|z - γ|²` plus
     subtracting a multiple of `f`, and works uniformly for all `1 ≤ p ≤ ∞`.
  3. *Typos:* Line 992 prints `|z - a|^p e^{-ε|z - a|²} < ε^{-p/2}` — `a` should be `γ`, and the
     exponent is missing the factor `p` (`e^{-pε|z-γ|²}`, since for `e^{-ε|z-γ|²}` the maximum is
     `(p/(2eε))^{p/2}`, which exceeds `ε^{-p/2}` when `p > 2e`).
  4. *Uniform peak function `g`:* Obtaining `‖g‖_{φ,p} ≤ K` independent of `γ` uses the uniform
     Bergman peak function (N-07).

- **N-21 (E/T, pp. 262–264, Jensen's formula and final convolution in §6):**
  1. *Case 1 missing `+ log R` (p. 263):* In Case 1 (`z ∈ Γ`), `f(z) = e^{ψ(z)} ≠ 0`, so `z` is
     counted in `n(z, s)` but is not a zero of `f`: `n(z, s) ≤ n_f(z, s) + 1`, which adds
     `∫_1^R (1/s) ds = log R` to the RHS of (6.1) (harmless after setting `ε = 1/R²`, changing
     `(2K + 1) log R` to `(2K + 2) log R`).
  2. *Typo (p. 263, line 1051):* Prints `f ∈ 𝓕^2_ψ` instead of `f ∈ 𝓕^p_ψ` (the very next line
     writes `‖f‖_{ψ,p}`).
  3. *Gap in the final convolution (pp. 263–264):* The paper asserts that there exist large `r`
     and `τ > 0` with `∫_2^r (n(z,s)/s) ds ≤ (2/π) ∫_0^r (∫_{D(z,s)} Δφ / s) ds - τ`, and
     convolves with `1_{D(0,R)}`. Because the LHS integral starts at `2` instead of `0`,
     integrating over `D(z, R)` gives
     `½π(r² - 4) n(z, R - r) ≤ r² ∫_{D(z, R+r)} Δφ - τ π R²`.
     Dividing by `½π(r² - 4) R²` produces a factor `r²/(r² - 4) = 1 + 4/(r² - 4)`, which adds
     up to `8M / (r² - 4)` to the RHS while subtracting `2τ / (r² - 4)`. Thus `τ > 0` alone is
     insufficient; one must choose `r` large enough that **`τ > 4M`** (possible since
     `δ m r - (2K + 2) log r → +∞`).
  4. *Simplifications found while formalizing (S):* (a) a single fixed shift
     `δ = min(1, δ_6, η)/4` (with `δ_6` from the repaired Lemma 6 and `η` the separation constant)
     serves both cases; (b) in Case 1 no distance check `e(γ) ≠ z` is needed, since injectivity of
     the perturbation already gives `e(γ) ≠ e(γ_0) = z`; (c) finiteness of `Γ ∩ D(z, s)` is never
     needed (an injection into the finite zero set of `f` suffices). The convolution step yields
     the explicit gap `D^+_φ(Γ) ≤ 2/π - (τ - 4M)/(π M (r² - 4))`.
  5. *Implicit steps (G, minor):* the identity `(2/π)∫_0^R (επs²)/s ds = εR²` and the integrability
     of `s ↦ μ(D(z,s))/s` near `0` use `μ(D(z,s)) ≤ Mπs²`; the `+1` of item 1 contributes
     `∫ ds/s` only over `s ≥ 1` (which is why the left side of (6.1) starts at `2`); zeros of `f`
     on `|w - z| = R` must be handled in Jensen's formula (they form a finite set).

### Section 7 (p. 264)

- **N-22 (E/T, p. 264, Lemma 8):** The statement misspells "sufficently" (for "sufficiently").
  In the proof, translating `f_j ∈ 𝓕^∞_{φ + ε_j |z|²}` using `T_{z_j} f_j` omits the classical
  Fock shift factor `e^{-ε_j (2 z̄_j z + |z_j|²)}` required to map `𝓕^∞_{φ + ε_j |z|²}`
  isometrically onto `𝓕^∞_{φ_{z_j} + ε_j |z|²}`. *(Formalization note: `lemma8` retains
  `hΓ : IsClosed Γ` to match `theorem3` and §§4–7's convention, though it also holds for non-closed
  `Γ` by closure invariance of `seqNorm φ ∞`.)*
  *(Confirmed by the formalization (`lemma8`, `SamplingNecessity/Lemma8Aux.lean`): with the
  factor, `|g_j(z)| e^{-φ_{z_j}(z) - ε_j|z|²} = |f_j(z + z_j)| e^{-φ(z + z_j) - ε_j|z + z_j|²}`
  exactly; without it `g_j` is not bounded by `e^{φ_{z_j} + ε_j|z|²}`. One also uses that
  `φ_{z_j} + ε_j|z|² → ψ` locally uniformly because `ε_j → 0`.)*

- **N-23 (G, p. 264, point removal for `1 ≤ p < ∞`):**
  1. For the first sentence ("removal of a point yields either a sampling sequence or a non-uniqueness
     set"), closedness of the projected range `π(Y)` when `Y ∩ ℂ e_{γ_0} = {0}` uses that
     `Y + ℂ e_{γ_0}` is closed (sum of a closed subspace and a 1-dimensional subspace; in Lean an
     elementary `Metric.infDist(e_{γ_0}, Y) > 0` argument avoids Hahn–Banach altogether; the
     formalization finally uses the even simpler dichotomy of item 4).
  2. For the second sentence (switching from `γ_0` to any `γ_1 ∈ Γ`), if `γ_1` is a zero of `f`
     of multiplicity `k ≥ 1`, one must divide by `(z - γ_1)^k` (not just `z - γ_1`), forming
     `g(z) = ((z - γ_0) / (z - γ_1)^k) f(z) ∈ 𝓕^p_φ`.
     *(Simplification (S), found while correcting the TeX: multiple zeros cannot occur. If `f` had a
     zero of order `≥ 2` at `γ_1`, then `g(z) = f(z)(z - γ_0)/(z - γ_1) ∈ 𝓕^p_φ` would vanish on all of
     `Γ` without being `≡ 0`, contradicting that `Γ` is sampling; so dividing by `z - γ_1` suffices.)*
  3. In the final paragraph, picking three distinct points `λ_1, λ_2, λ_3 ∈ Λ` requires knowing
     `#Λ ≥ 3`, which follows from `D^-_ψ(Λ) ≥ 2/π > 0` (Corollary 2).
  4. *Simplification (S):* closedness of `Y + ℂ e_{γ_0}` can be avoided altogether: either
     `|f(γ_0)| e^{-φ(γ_0)} ≤ c ‖f|(Γ∖{γ_0})‖_{φ,p}` for all `f ∈ 𝓕^p_φ` (and `Γ∖{γ_0}` is sampling),
     or there are `f_n` with `f_n(γ_0) = e^{φ(γ_0)}` and `‖f_n|(Γ∖{γ_0})‖ → 0`; by the sampling
     inequality `(f_n)` is Cauchy and its limit vanishes on `Γ∖{γ_0}` but not at `γ_0`.
  5. *Implicit step (G, minor):* passing from "all `e_γ` lie in `R(𝓕^p_φ)`" to "`Γ` is
     interpolating" uses density of finitely supported sequences in `ℓ^p` (true since `p < ∞`) and
     closedness of `R(𝓕^p_φ)` (from the sampling inequality and completeness of `𝓕^p_φ`).
  6. *Simplification (S):* `f/((z-λ_1)(z-λ_2)(z-λ_3))` is bounded by `K(1+|z|²)^{-3/2} e^{ψ(z)}` on
     all of `ℂ`, which is in `L^p` because `3p > 2`; no polar-coordinate splitting is needed.

### Section 8 (p. 265)

- **N-24 (E/T, p. 265, Final remarks on `0 < p < 1`):** Stray space before period in `as in [13] .`.
  Mathematically, printed: "all of the above arguments work also for `0 < p < 1`, except the proof
  of Lemma 3." In fact, as noted in N-04, Lemma 1's gradient bound for `|f|^r e^{-rφ}` fails for
  `0 < r < 1`, so (3.4) fails for `0 < p < 1` (one would have to use `r = 1` or the complex local
  derivative of N-19 instead); Proposition 4, Corollary 2, and §7 also fail as written via their
  dependence on Lemma 3; Lemma 6's proof fails via both (3.4) and lack of the triangle inequality;
  and in Proposition 1, the weighted `L^p` space for `0 < p < 1` is only a quasi-Banach space,
  though OMT still applies to `F`-spaces.

## 4. Port to Lean v4.37.0-rc2 (25 December 2026)

The project was moved from Lean / Mathlib v4.36.0 to Lean v4.37.0-rc2 and Mathlib `a7bad5a`. No statement of a main theorem and no
definition changed: `BDChallenge.lean` is the same file. Mathlib changed `MemLp`: for `p = 0` it now asks for a support of finite
measure, and it is no longer `eLpNorm < ∞` by definition. The statements here use only `eLpNorm`, whose definition is the same in the
two versions. Some proofs needed a small change (`memLp_iff_eLpNorm_of_ne_zero`), and a few lemmas of Mathlib have new names.
