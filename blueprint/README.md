# Blueprint: Ortega-Cerdà – Seip, *Beurling-type density theorems for weighted $L^p$ spaces of entire functions* (J. Analyse Math. 75, 1998)

**Source (authoritative):** J. Ortega-Cerdà and K. Seip, *Beurling-type density theorems for
weighted $L^p$ spaces of entire functions*, J. Analyse Math. **75** (1998), 247–266,
doi:10.1007/BF02788702, MR1655834. Page references `[p. 254]` refer to the journal pagination.

**Lean project:** Library `BeurlingDensity`, namespace `BD`, Lean `v4.37.0-rc2` / Mathlib `a7bad5a` (the blueprint was written for `v4.36.0`).
- `BeurlingDensity/Defs.lean`: statement-level definitions (imports only `Mathlib`).
- `BerndtssonOrtegaCerda/`: minimal 17-file plane subset vendored from the companion project
  [joaquimortega/MR1340337](https://github.com/joaquimortega/MR1340337) (Berndtsson–Ortega-Cerdà
  1995 = [1] of this paper), providing Hörmander's `L²` estimate `BOC.hormander`, local holomorphic
  approximation, Wirtinger/polar calculus, Pompeiu/Weyl, and Theorems 2(a)–(b) of [1].
- `BDChallenge.lean`, `BDSolution.lean`, `comparator/`: self-contained statement file and
  `lake comparator` verification.

## 1. What is formalized

Every main theorem, proposition, lemma, and corollary of the paper — including both necessity AND
sufficiency of Theorems 1 and 2 for all `1 ≤ p ≤ ∞`, as well as Christ's Theorems A and B — is
formalized **unconditionally** (no external hypotheses, no axioms beyond `propext`,
`Classical.choice`, `Quot.sound`):

| Paper | Content | Lean (`BD.*`) | Module |
|---|---|---|---|
| Theorem 1 (`1 ≤ p < ∞`, iff) | Sampling characterization for `𝓕^p_φ` | `theorem1` | M12 |
| Theorem 1 (`p = ∞`, iff) | Sampling characterization for `𝓕^∞_φ` | `theorem1_top` | M12 |
| Theorem 2 (`1 ≤ p ≤ ∞`, iff) | Interpolation characterization for `𝓕^p_φ` | `theorem2` | M12 |
| §2 remark (pp. 249–250) | General weight with positive disc mass & bounded log potential | `general_weight_reduction` | M01 |
| Theorem A (Christ [4], p. 251) | Weighted `L^p` `∂̄`-estimate (`1 ≤ p ≤ ∞`, uniform in `m, M`) | `theoremA` | M03 |
| Theorem B (Christ [4], p. 251) | Bergman kernel off-diagonal exponential decay | `theoremB` | M03 |
| Corollary of Thm B (pp. 251–252) | `P_φ` projects `L^p_φ` onto `𝓕^p_φ`; `𝓕^∞` vs `𝓕^{∞,0}` | `bergmanProj_projects`, `isSampling_top_iff_zero` | M03 |
| Lemma 1 (p. 252, corrected `r ≥ 1`) | Pointwise & gradient bounds (+ counterexample for `0 < r < 1`) | `lemma1_pointwise`, `lemma1_grad`, `lemma1_grad_false_of_lt_one` | M02 |
| Propositions 1, 2, 3 (pp. 253–254) | Finite union of separated, separated sampling subseq, interp ⇒ separated | `prop1`, `prop2`, `prop3` | M04 |
| Lemma 3 (p. 255) | Sampling stability under compactwise limits (`1 ≤ p ≤ ∞`) | `lemma3` | M06 |
| Theorem 3 (p. 256) | Beurling uniqueness characterization for `𝓕^∞_φ` sampling | `theorem3` | M06 |
| Lemma 4 (p. 256) | Ramanathan–Steger density comparison (`p = 2`) | `lemma4` | M07 |
| Corollary 1 (p. 258) | Nonstrict density bounds for `𝓕^2_φ` | `corollary1_sampling`, `corollary1_interp` | M08 |
| Proposition 4 (p. 258) | `𝓕^p_φ` sampling ⇒ `𝓕^2_{φ - ε|z|²}` sampling | `prop4` | M08 |
| Corollary 2 (p. 259) | `D⁻_φ(Γ) ≥ 2/π` for `𝓕^p_φ` sampling (`1 ≤ p ≤ ∞`) | `corollary2` | M08 |
| Lemmas 5, 6, 7 (pp. 260–262) | Linear interp (`0 < ε ≤ 1`), nonlinear perturbation stability, adding a point | `lemma5`, `lemma6`, `lemma7` | M09 |
| §6 (pp. 262–264) | Strict interpolation necessity `D⁺_φ(Γ) < 2/π` | `theorem2_necessity` | M10 |
| Lemma 8 & §7 (p. 264) | `𝓕^∞` stability & strict sampling necessity `D⁻_φ(Γ') > 2/π` | `lemma8`, `theorem1_necessity`, `theorem1_top_necessity` | M11 |

## 2. Global design decisions

1. **General distributional weights (no `C²` restriction):** `IsBoundedLapWeight φ μ m M` models
   arbitrary continuous subharmonic `φ` with `0 < m ≤ Δφ ≤ M` in the sense of distributions.
   Mollification `φ_δ = φ * η_δ ∈ C^∞(ℂ)` satisfies `0 ≤ φ_δ - φ ≤ M δ²` uniformly on `ℂ` (M01),
   giving exact norm equivalence, unchanged densities, and uniform convergence `φ_δ → φ` as `δ → 0`.
2. **Unified Delin–Berndtsson `∂̄`-engine for Theorems A and B (M03):** From `BOC.hormander` we
   prove a single weighted exponential-decay lemma for `L²`-minimal solutions of `∂̄u = g` with
   compactly supported `g`. Applied to a local reproducing datum it yields Theorem B (with `C, ε`
   depending only on `m, M`); combined with a unit-square partition and local Cauchy transforms it
   yields Theorem A for all `1 ≤ p ≤ ∞` (with `C` depending only on `m, M`).
3. **Corrected sign convention in §4 (NOTEBOOK N-09):** `phiTrans μ ζ` translates the Laplacian
   by `+ζ` (`Δφ_ζ(z) = Δφ(z + ζ)`), and `(T_ζ f)(z) = e^{q(z,ζ)} f(z + ζ)` maps `Γ` to `Γ - ζ`.
4. **Corrected nonlinear perturbation in Lemma 6 (NOTEBOOK N-19):** Using the complex derivative
   estimate on `f e^{-h_n}` (M02), Lemma 6 holds directly for any (not necessarily linear)
   interpolating sequence in `𝓕^p_φ` with `|γ_n - γ'_n| < δ`. This fixes both the broken phase
   argument in Lemma 6's printed proof and the `δ`-vs-`ε` dependency gap in §6.
5. **Sufficiency for general `1 ≤ p ≤ ∞` from `p = 2` (M12):** Vendored `BOC.theorem2a` and
   `BOC.theorem2b` give sufficiency for `p = 2` on the smooth regularization `2ψ`. Lemma 5 extends
   interpolation sufficiency to all `1 ≤ p ≤ ∞`; the 4-line Gaussian factor `f(w) e^{2ε w z̄ - ε|z|²}`
   extends sampling sufficiency to all `1 ≤ p ≤ ∞`.

## 3. Modules and dependency graph

| # | Blueprint | Lean (`BeurlingDensity/`) | Direct dependencies |
|---|---|---|---|
| M00 | `M00_Defs.md` | `Defs.lean` | Mathlib |
| M01 | `M01_Regularization.md` | `Regularization.lean` | M00, `BOC` |
| M02 | `M02_LocalEstimates.md` | `LocalEstimates.lean` | M00, M01, `BOC` |
| M03 | `M03_BergmanAndDbar.md` | `BergmanAndDbar.lean` | M00, M01, M02, `BOC` |
| M04 | `M04_BasicNecessary.md` | `BasicNecessary.lean` | M00, M02, M03 |
| M05 | `M05_Translations.md` | `Translations.lean` | M00, M01, `BOC` |
| M06 | `M06_CompactwiseLimits.md` | `CompactwiseLimits.lean` | M00, M02, M03, M04, M05 |
| M07 | `M07_Comparison.md` | `Comparison.lean` | M00, M02, M03, M04 |
| M08 | `M08_NonstrictDensity.md` | `NonstrictDensity.lean` | M00, M01, M02, M03, M04, M05, M06, M07, `BOC` |
| M09 | `M09_InterpStability.md` | `InterpStability.lean` | M00, M02, M03, M04 |
| M10 | `M10_InterpNecessity.md` | `InterpNecessity.lean` | M00, M01, M02, M04, M09 |
| M11 | `M11_SamplingNecessity.md` | `SamplingNecessity.lean` | M00, M02, M04, M05, M06, M08, M10 |
| M12 | `M12_Sufficiency.md` | `Sufficiency.lean` | M00, M01, M02, M08, M09, M10, M11 |
| M13 | `M13_Main.md` | `Main.lean` | M01–M12 |

```
M00 ──► M01 ──► M02 ──► M03 ──► M04 ──┬──► M07 ──────────────────────────┐
          │       │       │      │    │                                  │
          │       │       │      │    ├──► M09 ──► M10 ───────────────┐  │
          │       │       │      │    │                               ▼  ▼
          └───────┴───► M05 ──► M06 ──┴──────────────────────► M08 ──► M11 ──► M12 ──► M13
```
