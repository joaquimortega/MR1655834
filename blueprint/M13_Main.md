# M13 — Main Entry Point, Complete Public API, and Comparator Specification

**Lean module:** [`BeurlingDensity/Main.lean`](../BeurlingDensity/Main.lean)
**Paper reference:** J. Ortega-Cerdà and K. Seip, *Beurling-type density theorems for weighted $L^p$ spaces of entire functions*, J. Analyse Math. **75** (1998), 247–266 (MR1655834).

`BeurlingDensity/Main.lean` is the umbrella module that imports all 13 implementation modules
M00–M12 and exposes the entire formalized API of the paper under namespace `BD`.

---

## 1. Verbatim Lean Module (`BeurlingDensity/Main.lean`)

```lean
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits
import BeurlingDensity.Comparison
import BeurlingDensity.NonstrictDensity
import BeurlingDensity.InterpStability
import BeurlingDensity.InterpNecessity
import BeurlingDensity.SamplingNecessity
import BeurlingDensity.Sufficiency

/-!
# Main entry point — Beurling-type density theorems for weighted `L^p` spaces of entire functions

Imports all modules M00–M12 of the formalization of J. Ortega-Cerdà and K. Seip,
*Beurling-type density theorems for weighted `L^p` spaces of entire functions*,
J. Analyse Math. **75** (1998), 247–266 (MR1655834).
-/
```

---

## 2. Complete Public API Catalog (`namespace BD`)

### 2.1 Statement-level definitions (M00 — `Defs.lean`, imports only `Mathlib`)

| Category | Declarations |
|---|---|
| Calculus & weak $\bar\partial$ | `dbar`, `paperLap`, `IsWeakDbarSol` |
| Subharmonic weights (§2) | `IsSubharmonicWeight`, `IsBoundedLapWeight`, `IsGenSubharmonicWeight` |
| Spaces & properties (§2–§6) | `fockNorm`, `MemFock`, `MemFockZero`, `seqNorm`, `IsSampling`, `IsSamplingZero`, `IsInterpolating`, `interpConst`, `IsLinearInterpolatingWith`, `IsUniquenessSet` |
| Separation & densities (§2) | `IsSeparated`, `IsFiniteUnionSeparated`, `densityQuot`, `lowerDensity`, `upperDensity`, `criticalDensity` |
| Bergman kernel (§3) | `IsBergmanKernel` |
| Translations & hull (§4) | `phiKernel`, `translateMeasure`, `phiTrans`, `frechetDist`, `TendstoCompactwise`, `WeakLimitSet` |

*(Additional non-statement helper definition in M03: `bergmanProj`.)*

### 2.2 Public theorems across modules M01–M12

| Module | Lean declaration (`BD.*`) | Paper reference / Role |
|---|---|---|
| **M01** (`Regularization.lean`) | `paperLap_eq_boc_lap`, `dbar_eq_boc_dbar`, `isWeakDbarSol_iff_boc` | Definitional bridges to `BOC` |
| | `isBoundedLapWeight_of_contDiff`, `isBoundedLapWeight_quadratic`, `isBoundedLapWeight_add_quadratic`, `exists_isBoundedLapWeight_sub_quadratic` | Weight constructors & quadratic shifts |
| | `exists_smooth_mollification`, `riesz_jensen` | Smooth mollification $\varphi_\delta$ & Riesz–Jensen formula |
| | `fockNorm_le_of_abs_sub_le`, `memFock_iff_of_abs_sub_le`, `memFockZero_iff_of_abs_sub_le`, `seqNorm_le_of_abs_sub_le`, `isSampling_iff_of_abs_sub_le`, `isSamplingZero_iff_of_abs_sub_le`, `isInterpolating_iff_of_abs_sub_le`, `isUniquenessSet_iff_of_abs_sub_le` | Norm/space/property transfer under bounded perturbations |
| | `lowerDensity_le_upperDensity`, `mul_lowerDensity_add_quadratic_le`, `lowerDensity_le_mul_add_quadratic`, `upperDensity_sub_quadratic_le` | Density comparisons under $\pm\varepsilon|z|^2$ |
| | `general_weight_reduction` | §2 remark (pp. 249–250): general weights with positive disc mass & bounded log potential |
| **M02** (`LocalEstimates.lean`) | `exists_local_holo_approx_deriv`, `exists_local_pointwise_bound`, `exists_local_complex_perturbation` | Local holomorphic approximation & complex perturbation engine |
| | `lemma1_pointwise`, `lemma1_lipschitz`, `lemma1_grad`, `lemma1_grad_false_of_lt_one` | **Lemma 1** (p. 252, corrected $r \ge 1$) + counterexample for $0 < r < 1$ (N-04) |
| | `plancherel_polya_local`, `plancherel_polya`, `local_oscillation_sum` | Plancherel–Pólya inequalities (3.3)–(3.4) (p. 253) |
| | `fock_tsum_memFock`, `exists_subseq_tendstoLocallyUniformly_fock` | Completeness of $\mathcal{F}^p_\varphi$ & Montel normal families |
| **M03** (`BergmanAndDbar.lean`) | `delin_berndtsson_decay` | Unified Delin–Berndtsson $\bar\partial$ exponential-decay engine |
| | `theoremB`, `bergmanKernel_diag_lower`, `exists_uniform_peak` | **Theorem B** (Christ [4], p. 251), diagonal lower bound, uniform peak functions (N-07) |
| | `theoremA` | **Theorem A** (Christ [4], p. 251): weighted $L^p$ $\bar\partial$-estimate ($1 \le p \le \infty$) |
| | `bergmanProj_projects`, `bergmanProj_indicator_approx`, `exists_l1_reproducing_of_isSamplingZero`, `isSampling_top_iff_zero` | Corollaries of Theorem B (pp. 251–252, 256, 259, N-11) |
| **M04** (`BasicNecessary.lean`) | `prop1`, `prop2`, `interpConst_lt_top`, `prop3` | **Propositions 1, 2, 3** (pp. 253–254) & non-circular finiteness of $M_\Gamma$ (N-08) |
| **M05** (`Translations.lean`) | `phiTrans_isBoundedLapWeight`, `phiTrans_growth`, `phiTrans_equicontinuous`, `exists_translation_holo`, `translation_isometry`, `isSampling_translate_iff`, `phiTrans_add_quadratic`, `exists_subseq_phiTrans_tendsto`, `exists_isBoundedLapWeight_of_tendstoLocallyUniformly` | §4 growth-normalized translates $\varphi_\zeta$ & isometric $T_\zeta$ (corrected sign, N-09) |
| **M06** (`CompactwiseLimits.lean`) | `tendstoCompactwise_iff_fell`, `exists_subseq_tendstoCompactwise`, `isSeparated_of_tendstoCompactwise`, `weakLimitSet_compact` | Beurling compactwise convergence & compactness of $W(\Gamma, \varphi)$ |
| | `lemma3`, `theorem3` | **Lemma 3** & **Theorem 3** (pp. 255–256, N-11, N-12) |
| **M07** (`Comparison.lean`) | `lemma4` | **Lemma 4** (Ramanathan–Steger comparison, pp. 256–258, N-13–N-15) |
| **M08** (`NonstrictDensity.lean`) | `exists_separated_with_density`, `isInterpolating_two_of_upperDensity_lt`, `isSampling_two_of_lowerDensity_gt` | Test sequence construction & bridge to `BOC.theorem2a`/`BOC.theorem2b` |
| | `corollary1_sampling`, `corollary1_interp`, `prop4`, `corollary2` | **Corollary 1**, **Proposition 4**, **Corollary 2** (pp. 258–259, N-16, N-17) |
| **M09** (`InterpStability.lean`) | `lemma5`, `lemma6`, `lemma7_function_uniform`, `lemma7` | **Lemmas 5, 6, 7** (pp. 260–262, N-18–N-20) |
| **M10** (`InterpNecessity.lean`) | `jensen_density_bound`, `theorem2_necessity` | Inequality (6.1) & **Theorem 2 necessity** (pp. 262–264, N-21) |
| **M11** (`SamplingNecessity.lean`) | `lemma8`, `theorem1_top_necessity`, `not_isSampling_and_isInterpolating`, `isSampling_diff_singleton`, `theorem1_necessity` | **Lemma 8**, point removal, & **Theorem 1 necessity** (p. 264, N-22, N-23) |
| **M12** (`Sufficiency.lean`) | `theorem2_sufficiency`, `theorem1_top_sufficiency`, `theorem1_sufficiency` | Sufficiency for all $1 \le p \le \infty$ (p. 249, N-03) |
| | `theorem1`, `theorem1_top`, `theorem2` | **Main Theorems 1 & 2** (p. 249, full biconditionals) |

---

## 3. Comparator Theorem List (`BDChallenge.lean` / `BDSolution.lean`)

The self-contained comparator verification (`lake comparator`, configured via `BDChallenge` and
`BDSolution` in `lakefile.toml`) copies `BeurlingDensity/Defs.lean` verbatim (depending *only* on
`Mathlib`) and checks exact definitional equality of theorem types plus standard-axiom purity
(`propext`, `Classical.choice`, `Quot.sound` only, no `sorryAx`) for all headline results of the
paper:

### Tier 1 — Headline Theorems of the Paper (Main Results)

| # | Lean declaration | Module | Paper result |
|---|---|---|---|
| 1 | `BD.theorem1` | M12 | **Theorem 1** ($1 \le p < \infty$, iff sampling characterization) |
| 2 | `BD.theorem1_top` | M12 | **Theorem 1** ($p = \infty$, iff sampling characterization) |
| 3 | `BD.theorem2` | M12 | **Theorem 2** ($1 \le p \le \infty$, iff interpolation characterization) |
| 4 | `BD.general_weight_reduction` | M01 | **§2 remark** (pp. 249–250, reduction of general subharmonic weights) |

### Tier 2 — Named Paper Theorems, Propositions, Lemmas, and Corollaries

| # | Lean declaration | Module | Paper result |
|---|---|---|---|
| 5 | `BD.theoremA` | M03 | **Theorem A** (Christ [4], weighted $L^p$ $\bar\partial$-estimate, $1 \le p \le \infty$) |
| 6 | `BD.theoremB` | M03 | **Theorem B** (Christ [4], Bergman kernel exponential decay) |
| 7 | `BD.isSampling_top_iff_zero` | M03 | **Corollary of Theorem B** ($\mathcal{F}^\infty$ vs $\mathcal{F}^{\infty,0}$ sampling) |
| 8 | `BD.lemma1_pointwise` | M02 | **Lemma 1** (pointwise bound) |
| 9 | `BD.lemma1_grad` | M02 | **Lemma 1** (gradient bound, corrected $r \ge 1$) |
| 10 | `BD.lemma1_grad_false_of_lt_one` | M02 | **Counterexample** to printed Lemma 1 for $0 < r < 1$ (N-04) |
| 11 | `BD.prop1` | M04 | **Proposition 1** (Plancherel–Pólya upper bound $\iff$ finite union of separated) |
| 12 | `BD.prop2` | M04 | **Proposition 2** (separated sampling subsequence) |
| 13 | `BD.prop3` | M04 | **Proposition 3** (interpolating $\implies$ uniformly separated) |
| 14 | `BD.lemma3` | M06 | **Lemma 3** (sampling stability under compactwise limits) |
| 15 | `BD.theorem3` | M06 | **Theorem 3** (Beurling uniqueness characterization for $\mathcal{F}^\infty_\varphi$) |
| 16 | `BD.lemma4` | M07 | **Lemma 4** (Ramanathan–Steger comparison lemma for $p = 2$) |
| 17 | `BD.corollary1_sampling` | M08 | **Corollary 1** (sampling part, $p = 2$) |
| 18 | `BD.corollary1_interp` | M08 | **Corollary 1** (interpolating part, $p = 2$) |
| 19 | `BD.prop4` | M08 | **Proposition 4** ($\mathcal{F}^p_\varphi$ sampling $\implies \mathcal{F}^2_{\varphi - \varepsilon|z|^2}$ sampling) |
| 20 | `BD.corollary2` | M08 | **Corollary 2** ($D^-_\varphi(\Gamma) \ge 2/\pi$ for $1 \le p \le \infty$) |
| 21 | `BD.lemma5` | M09 | **Lemma 5** (linear interpolation on $\varphi + \varepsilon|z|^2$, $0 < \varepsilon \le 1$, all $p'$) |
| 22 | `BD.lemma6` | M09 | **Lemma 6** (repaired nonlinear perturbation stability in $\mathcal{F}^p_\varphi$) |
| 23 | `BD.lemma7` | M09 | **Lemma 7** (adding a point in $\mathcal{F}^p_{\varphi + \varepsilon|z - \gamma|^2}$, $0 < \varepsilon \le 1$) |
| 24 | `BD.lemma8` | M11 | **Lemma 8** ($\mathcal{F}^\infty_\varphi$ sampling stability under $+\varepsilon|z|^2$) |

*(Note: `bergmanProj_projects` uses `BD.bergmanProj`, which is defined in `BergmanAndDbar.lean` rather than `Defs.lean`; if included in `BDChallenge.lean`, `bergmanProj` can either be expanded inline or moved to `Defs.lean`. All 24 declarations listed above use exclusively definitions from `BeurlingDensity/Defs.lean` and `Mathlib`.)*

---

## 4. Global Module Dependency Diagram

### Direct `.lean` import table

| Module | File | Direct `BeurlingDensity.*` imports | Direct `BerndtssonOrtegaCerda.*` imports |
|---|---|---|---|
| **M00** | `Defs.lean` | *(Mathlib only)* | — |
| **M01** | `Regularization.lean` | M00 | `Defs`, `Calculus.Polar`, `Potential.Radial` |
| **M02** | `LocalEstimates.lean` | M00, M01 | `Complex.LocalApprox`, `Geometry.Separated` |
| **M03** | `BergmanAndDbar.lean` | M00, M01, M02 | `Dbar.Hormander`, `Complex.Pompeiu`, `Complex.Weyl` |
| **M04** | `BasicNecessary.lean` | M00, M02, M03 | — |
| **M05** | `Translations.lean` | M00, M01 | `Complex.Weyl` |
| **M06** | `CompactwiseLimits.lean` | M00, M02, M03, M04, M05 | — |
| **M07** | `Comparison.lean` | M00, M02, M03, M04 | — |
| **M08** | `NonstrictDensity.lean` | M00, M01, M03, M04, M05, M06, M07 | `Plane.Averaged` (`BOC.theorem2a`, `BOC.theorem2b`) |
| **M09** | `InterpStability.lean` | M00, M02, M03, M04 | — |
| **M10** | `InterpNecessity.lean` | M00, M01, M02, M04, M09 | — |
| **M11** | `SamplingNecessity.lean` | M00, M02, M04, M05, M06, M08, M10 | — |
| **M12** | `Sufficiency.lean` | M00, M01, M02, M08, M09, M10, M11 | — |
| **M13** | `Main.lean` | M00–M12 | — |

### Global architecture graph

```mermaid
flowchart TD
    Mathlib["Mathlib v4.36.0"] --> M00["M00 Defs.lean"]
    BOC["BerndtssonOrtegaCerda (vendored [1])"] --> M01["M01 Regularization"]
    BOC --> M02["M02 LocalEstimates (Lemma 1, P-P)"]
    BOC --> M03["M03 BergmanAndDbar (Thms A & B)"]
    BOC --> M05["M05 Translations (φ_ζ, T_ζ)"]
    BOC --> M08["M08 NonstrictDensity (Cor 1, Prop 4, Cor 2)"]

    M00 --> M01
    M01 --> M02
    M01 --> M03
    M02 --> M03
    M02 --> M04["M04 BasicNecessary (Props 1-3)"]
    M03 --> M04
    M01 --> M05

    M03 --> M06["M06 CompactwiseLimits (Lemma 3, Thm 3)"]
    M04 --> M06
    M05 --> M06

    M03 --> M07["M07 Comparison (Lemma 4)"]
    M04 --> M07

    M06 --> M08
    M07 --> M08

    M03 --> M09["M09 InterpStability (Lemmas 5-7)"]
    M04 --> M09

    M01 --> M10["M10 InterpNecessity (Thm 2 nec)"]
    M09 --> M10

    M06 --> M11["M11 SamplingNecessity (Lemma 8, Thm 1 nec)"]
    M08 --> M11
    M10 --> M11

    M08 --> M12["M12 Sufficiency & Full Thms 1-2"]
    M09 --> M12
    M10 --> M12
    M11 --> M12

    M12 --> M13["M13 Main.lean"]
```

```
                         ┌───────────────► M07 ──────────┐
                         │                               ▼
M00 ──► M01 ──► M02 ──► M03 ──► M04 ──► M06 ──────────► M08 ──┐
         │       │               │       ▲               │    │
         │       └──────► M05 ───┴───────┘               ▼    ▼
         │                       │               ┌────► M11 ──► M12 ──► M13
         │                       └──► M09 ──► M10┤              ▲ ▲
         │                             │         └──────────────┘ │
         └─────────────────────────────┴──────────────────────────┘
```
