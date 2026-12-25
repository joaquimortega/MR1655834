# Formalization of Ortega-Cerdà – Seip, *Beurling-type density theorems for weighted L^p spaces of entire functions* (1998)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, K. Seip, *Beurling-type density theorems for weighted `L^p` spaces of entire
> functions*, J. Analyse Math. **75** (1998), 247–266.
> [doi:10.1007/BF02788702](https://doi.org/10.1007/BF02788702), MR1655834.

Page references ("p. 254") are to the journal pagination. A corrected version of the paper, which
incorporates the errata found during the formalization, is in [`fixed/paper.pdf`](fixed/paper.pdf).

## What the paper proves

Let `φ` be a subharmonic function on `ℂ` with `0 < m ≤ Δφ ≤ M` (`Δ = ∂²/∂z∂z̄`), and let `𝓕^p_φ`
(`1 ≤ p ≤ ∞`) be the space of entire functions `f` with `f e^{-φ} ∈ L^p(ℂ)`. A set `Γ ⊂ ℂ` is
*sampling* if `‖f‖_{φ,p} ≍ ‖f|Γ‖_{φ,p}`, and *interpolating* if every datum with finite weighted
`ℓ^p` norm is the restriction of some `f ∈ 𝓕^p_φ`. The uniform densities `D^±_φ(Γ)` compare
`#(Γ ∩ D(z, r))` with the Laplacian mass `∫_{D(z,r)} Δφ`.

- **Theorem 1.** `Γ` is sampling for `𝓕^p_φ` iff (for `p < ∞`) it is a finite union of uniformly
  separated sequences and it contains a uniformly separated `Γ'` with `D⁻_φ(Γ') > 2/π`.
- **Theorem 2.** `Γ` is interpolating for `𝓕^p_φ` iff it is uniformly separated and
  `D⁺_φ(Γ) < 2/π`.
- **Theorem 3.** Beurling's characterization: `Γ` is sampling for `𝓕^∞_φ` iff every weak limit
  `(Λ, ψ) ∈ W(Γ, φ)` has `Λ` a uniqueness set for `𝓕^∞_ψ`.

## Status

**Everything is proved, with no `sorry`, no extra axioms, and no hypotheses standing for external
results.** The 24 main theorems of `comparator/statements.lean` depend only on `propext`,
`Classical.choice` and `Quot.sound`, and are checked by
[comparator](https://github.com/leanprover/comparator) against the self-contained statement file
`BDChallenge.lean` (log: `comparator/last_run.log`).

| Paper | Lean (namespace `BD`) |
|---|---|
| Theorem 1 (`1 ≤ p < ∞`, `p = ∞`) | `theorem1`, `theorem1_top` |
| Theorem 2 (`1 ≤ p ≤ ∞`) | `theorem2` |
| Theorem 3 | `theorem3` |
| Theorems A and B of Christ (quoted, p. 251) — **proved**, constants depending only on `m, M` | `theoremA`, `theoremB` |
| §2 remark on general weights | `general_weight_reduction` |
| Lemma 1 (gradient bound for `r ≥ 1`; counterexample for `0 < r < 1`) | `lemma1_pointwise`, `lemma1_grad`, `lemma1_grad_false_of_lt_one` |
| Propositions 1–3 | `prop1`, `prop2`, `prop3` |
| Lemma 3, 𝓕^∞ vs 𝓕^{∞,0} sampling | `lemma3`, `isSampling_top_iff_zero` |
| Lemma 4 (Ramanathan–Steger comparison) | `lemma4` |
| Corollary 1, Proposition 4, Corollary 2 | `corollary1_sampling`, `corollary1_interp`, `prop4`, `corollary2` |
| Lemmas 5, 6, 7 (stability of interpolation) | `lemma5`, `lemma6`, `lemma7` |
| Lemma 8 | `lemma8` |

**Corrected statements.** Where the printed statement is false or ill-posed, the Lean statement is
the corrected one: Lemma 1 for `r ≥ 1` (N-04), Lemmas 5 and 7 for `0 < ε ≤ 1` (N-18, N-20),
Proposition 4 for finite unions of separated sequences (N-17), Lemma 6 in a repaired nonlinear form
(N-19). Theorem 3 keeps the hypothesis that `Γ` is closed (the paper's convention), although it is
not needed; it is marked `_hΓ`. See `formalization.yaml` (`fidelity`) for all modelling choices.

**Not formalized.** The final remark of §8 on `0 < p < 1` (partly false; NOTEBOOK N-24).

## Errata

[`NOTEBOOK.md`](NOTEBOOK.md) records every error, gap, typo and simplification found during the
formalization (entries N-01–N-25), and the differences between the authors' preprint and the
printed paper (P-01–P-10). The most serious: a sign error in the translation operators of §4
(N-09); a broken phase argument in the proof of Lemma 6, and a `δ`-versus-`ε` circularity when it
is combined with Lemma 5 in §6 (N-19, repaired by a nonlinear perturbation lemma in `𝓕^p_φ`
itself); a missing Fock shift factor in Lemma 8 (N-22); the final convolution of §6 needs `τ > 4M`,
not `τ > 0` (N-21); Lemma 1's gradient bound fails for `r < 1` (N-04).

`fixed/paper.pdf` is the paper with these corrections, with as few changes as possible (errata and
typos fixed, gaps filled by the shortest argument, simplifications not applied).

## Building and checking

```sh
lake exe cache get                      # Mathlib oleans (Lean v4.37.0-rc2 / Mathlib a7bad5a)
lake build BeurlingDensity              # the library: 0 errors, 0 warnings
python3 scripts/check_statements.py     # no statement changed since the reviewed scaffold
python3 scripts/check_main_statements.py
python3 scripts/make_challenge.py       # regenerate BDChallenge.lean + comparator/config.json
lake comparator --config comparator/config.json
```

## Layout

| Path | Content |
|---|---|
| `BeurlingDensity/Defs.lean` | All definitions used in the main statements (imports only Mathlib; copied verbatim into `BDChallenge.lean`). |
| `BeurlingDensity/*.lean` | Modules M01–M12 (see `blueprint/README.md` for the dependency graph); auxiliary files in the folder of each module. |
| `BerndtssonOrtegaCerda/` | Vendored plane subset of the companion formalization of Berndtsson–Ortega-Cerdà (1995), [MR1340337](https://github.com/joaquimortega/MR1340337): Hörmander's estimate and the `p = 2` theorems used for sufficiency (`VENDORED.md`). |
| `blueprint/` | Detailed blueprint with proofs and verbatim Lean statements, one file per module. |
| `reviews/` | Independent referee reports on the blueprint and the statements. |
| `comparator/`, `BDChallenge.lean`, `BDSolution.lean` | Comparator setup. |
| `fixed/paper.pdf` | Corrected paper (its AMS-TeX source and the red-marked version are kept locally). |
| `NOTEBOOK.md` | Errata and remarks. |
| `formalization.yaml` | Metadata ([schema v0.4](https://github.com/mathlib-initiative/formalization.yaml)). |

## Quality pass (Tau Ceti filters)

Mechanical filters, all passing on the final tree (run again after the port to Lean v4.37.0-rc2):

- no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `have _ := h` workarounds
  anywhere in `BeurlingDensity/` (`grep`); axioms of all main results: `propext`,
  `Classical.choice`, `Quot.sound`;
- `lake build BeurlingDensity` with the Mathlib standard linter set
  (`weak.linter.mathlibStandardSet`, `unusedVariables.analyzeTactics`, `longFile = 1500`):
  **0 warnings, 0 infos**; every file has a Mathlib-style copyright header and a module docstring;
  longest file 1459 lines;
- Mathlib environment linters (`#lint in BeurlingDensity`, 14 linters incl. `docBlame`,
  `unusedArguments`): **0 errors in 1161 declarations**;
- all 52 files are in the import closure of `BeurlingDensity.Main` (so all are compiled and
  linted by `lake build BeurlingDensity`); no duplicate imports.

Not applied (or only partly):

- Tau Ceti requires every file to be a `module`; here only `Defs.lean` is (it must be, for the
  comparator challenge); the proof files use plain `import`.
- Tau Ceti's size guard for *new* files (1000–1250 lines) is not met by 5 files (1257–1459 lines);
  all files are within the 1500-line `longFile` limit.
- The Mathlib header linter only inspects files imported directly by the library root (here
  `Main.lean`); the copyright headers of the other files were added by a script and are not
  linter-checked.
- The vendored library `BerndtssonOrtegaCerda/` (companion project) was outside the pass.

```
Quality pass:
- Q1 Mathlib duplicates: changed — ennreal_mul_iSup/ennreal_mul_iInf replaced by ENNReal.mul_iSup /
  ENNReal.mul_iInf_of_ne; a private contDiff lemma replaced by its BOC original; Module.Basis.span
  used instead of a hand-built basis.
- Q2 project duplicates: changed — removed copies created during parallel implementation: the
  𝓕^p_φ Banach structure (now BasicNecessary/FockBanach.FockSpaceElt), the weighted Hölder lemma
  (3 copies → lintegral_mul_rpow_le_of_one_le), Gaussian integral/sum helpers (→ Gaussian.lean),
  fockNorm_add_le/fockNorm_smul, isUniquenessSet_of_isSampling, the L² square-root lemmas of
  Theorems A/B (→ TheoremABSharedAux), and lemmas inlined twice in theorem3/Lemma 8.
- Q3 hypotheses: changed — unused hypotheses dropped (isSeparated_of_tendstoCompactwise,
  genWeight_ball_le, dbar_bump_rescaled, ball_sandwiched_of_kernel, fockSubspace and helpers);
  an instance used only by type-class resolution made instance-implicit (lipschitz_conv_kernel);
  kept: `IsClosed Γ` in theorem3 (unused, `_hΓ`) for fidelity with the paper's statement.
- Q4 section variables: checked — the only `variable` block (ConvolutionAux) has plain implicit
  binders; no unused instance binders.
- Q5 proofs: changed (partly declined) — every declaration over 100 lines was split (49 of them,
  up to 807 lines, e.g. the Riesz-representation argument for weak limits of weights, Theorem A's
  local solutions, Lemma 3, Lemmas 5–6); no declaration now exceeds 100 lines (1100 declarations).
  121 declarations of 51–100 lines remain and were not split (declined: out of scope of this
  pass).
```

## Provenance

Formalized by Claude (Anthropic) agents in Claude Code, directed by J. Ortega-Cerdà: a coordinating
Opus session (blueprint, review, verification, merges) and Sonnet subagents (implementation and
refactoring) working in separate git worktrees. Details in `formalization.yaml`.

## License

Apache 2.0 (see `LICENSE`).
