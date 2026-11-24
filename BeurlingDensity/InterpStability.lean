import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.InterpStability.CommonAux
import BeurlingDensity.InterpStability.GaussianAux
import BeurlingDensity.InterpStability.Lemma5Aux
import BeurlingDensity.InterpStability.Lemma6Aux
import BeurlingDensity.InterpStability.Lemma7Aux

/-!
# M09 — Interpolation stability (Lemmas 5, 6, 7)

Formalization of the stability results of §6 (pp. 260–262):
- **Lemma 5** (p. 260, corrected for `0 < ε ≤ 1` and generalized to any target exponent
  `1 ≤ p' ≤ ∞`, NOTEBOOK N-18);
- **Lemma 6** (pp. 261–262, repaired via complex local derivatives to hold directly for any
  interpolating sequence in `𝓕^p_φ` without linearity or `+ε|z|²`, NOTEBOOK N-19);
- **Lemma 7** (p. 262, both the uniform single-point vanishing function needed in M10 and the full
  interpolation statement for `Γ ∪ {γ}` with `0 < ε ≤ 1`, NOTEBOOK N-20).

See `blueprint/M09_InterpStability.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Lemma 5: Linear interpolation on `φ + ε|z|²` -/

/-- **Lemma 5 (p. 260, corrected `0 < ε ≤ 1`, generalized to all `1 ≤ p' ≤ ∞`, NOTEBOOK N-18):**
If `Γ` is interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then there is `K : ℝ≥0` such that for every
`1 ≤ p'` and every `0 < ε ≤ 1`, `Γ` is a linear interpolating sequence for `𝓕^{p'}_{φ + ε|z|²}`
with constant at most `K / ε`. -/
theorem lemma5 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (p' : ℝ≥0∞), 1 ≤ p' → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      IsLinearInterpolatingWith (fun z ↦ φ z + ε * ‖z‖ ^ 2) p' Γ (K * (Real.toNNReal ε)⁻¹) := by
  obtain ⟨η, hη, hsep⟩ := prop3 hφ hp hI
  have hI_lt : interpConst φ p Γ < ∞ := interpConst_lt_top hφ hp hI
  set M₀ : ℝ := (interpConst φ p Γ).toReal + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hI_lt_M₀ : interpConst φ p Γ < ENNReal.ofReal M₀ := by
    rw [← ENNReal.ofReal_toReal hI_lt.ne]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr (by linarith)
  obtain ⟨C₁, hC₁, f_lag, hf_diff, hf_one, hf_zero, hf_pt⟩ :=
    exists_lagrange_family hφ hp hM₀_pos hI_lt_M₀
  set K_real : ℝ := C₁ * M₀ * gaussConst η
  have hK_real : 0 < K_real := by
    have : 0 < gaussConst η := (Real.pi_pos).trans_le (pi_le_gaussConst η)
    positivity
  set K : ℝ≥0 := Real.toNNReal K_real
  have hK_pos : 0 < K := Real.lt_toNNReal_iff_coe_lt.mpr hK_real
  refine ⟨K, hK_pos, fun p' hp' ε hε hε1 ↦ ?_⟩
  set ψ : ℂ → ℝ := fun z ↦ φ z + ε * ‖z‖ ^ 2
  have hψ_cont : Continuous ψ :=
    hφ.subharmonic.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  have hB_le : ∀ b, seqNorm ψ p' Γ b < ∞ → ∀ γ : Γ,
      ‖b γ‖ * Real.exp (-ψ γ) ≤ (seqNorm ψ p' Γ b).toReal := fun b hb γ ↦ by
    have h1 := ENNReal.toReal_mono hb.ne (seqNorm_apply_le hp' b γ.2)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hT_bd : ∀ (b : ℂ → ℂ) (γ : Γ) (z : ℂ),
      ‖lagTerm ε (f_lag γ) γ (b γ) z‖ * Real.exp (-ψ z) ≤
        C₁ * M₀ * (‖b γ‖ * Real.exp (-ψ γ)) * Real.exp (-ε * ‖z - γ‖ ^ 2) :=
    fun b γ z ↦ norm_lagTerm_mul_exp_le (fun w ↦ hf_pt γ w) (b γ) z
  have hbd : ∀ b, seqNorm ψ p' Γ b < ∞ → ∀ (γ : Γ) (z : ℂ),
      ‖lagTerm ε (f_lag γ) γ (b γ) z‖ * Real.exp (-ψ z) ≤
        C₁ * M₀ * (seqNorm ψ p' Γ b).toReal * Real.exp (-ε * ‖z - γ‖ ^ 2) :=
    fun b hb γ z ↦ (hT_bd b γ z).trans (by have := hB_le b hb γ; gcongr)
  have hsumm_norm : ∀ b, seqNorm ψ p' Γ b < ∞ → ∀ z : ℂ,
      Summable (fun γ : Γ ↦ ‖lagTerm ε (f_lag γ) γ (b γ) z‖) := fun b hb z ↦
    summable_norm_of_gaussian_bound hη hsep hε hε1 _ z fun γ ↦ hbd b hb γ z
  have hsumm : ∀ b, seqNorm ψ p' Γ b < ∞ → ∀ z : ℂ,
      Summable (fun γ : Γ ↦ lagTerm ε (f_lag γ) γ (b γ) z) :=
    fun b hb z ↦ (hsumm_norm b hb z).of_norm
  have hL_diff : ∀ b, seqNorm ψ p' Γ b < ∞ → Differentiable ℂ (lagSum ε f_lag b) :=
    fun b hb ↦ differentiable_tsum_of_gaussian_bound hη hsep hψ_cont hε hε1
      (by positivity) _ (fun γ ↦ differentiable_lagTerm (hf_diff γ) γ _) (hbd b hb)
  have hK_coe : ((K * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (K_real / ε) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ hK_real.le, Real.coe_toNNReal _ hε.le, div_eq_mul_inv]
  refine ⟨lagSum ε f_lag, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    ext z
    refine tsum_congr fun γ ↦ ?_
    simp only [lagTerm]; rw [hab γ.1 γ.2]
  · intro a b ha hb z
    dsimp only [lagSum]
    have heq : (fun γ : Γ ↦ lagTerm ε (f_lag γ) γ ((a + b) γ) z) =
        fun γ : Γ ↦ lagTerm ε (f_lag γ) γ (a γ) z + lagTerm ε (f_lag γ) γ (b γ) z := by
      ext γ; simp only [lagTerm, Pi.add_apply]; ring
    rw [heq, (hsumm a ha z).tsum_add (hsumm b hb z)]
  · intro c a _ha z
    dsimp only [lagSum]
    have heq : (fun γ : Γ ↦ lagTerm ε (f_lag γ) γ ((c • a) γ) z) =
        fun γ : Γ ↦ c * lagTerm ε (f_lag γ) γ (a γ) z := by
      ext γ; simp only [lagTerm, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, tsum_mul_left]
  · intro b hb
    have hdiff := hL_diff b hb
    have hpt_L : ∀ z : ℂ, ENNReal.ofReal (‖lagSum ε f_lag b z‖ * Real.exp (-ψ z)) ≤
        ENNReal.ofReal (C₁ * M₀) *
          ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
            ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := fun z ↦
      ofReal_norm_tsum_mul_exp_le (by positivity) _ (fun γ ↦ ‖b γ‖ * Real.exp (-ψ γ))
        (fun γ ↦ by positivity) z (hsumm_norm b hb z) fun γ ↦ (hT_bd b γ z).trans_eq (by ring)
    have hnorm : fockNorm ψ p' (lagSum ε f_lag b) ≤
        (K * (Real.toNNReal ε)⁻¹ : ℝ≥0) * seqNorm ψ p' Γ b := by
      rw [hK_coe]
      exact fockNorm_le_of_gaussian_bound hη hsep hψ_cont hε hε1 hp' (by positivity) b _
        hdiff.continuous hpt_L
    exact ⟨⟨hdiff, hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hb)⟩,
      fun γ₀ hγ₀ ↦ lagSum_apply_of_mem hf_one hf_zero b hγ₀, hnorm⟩

/-! ### Lemma 6: Repaired nonlinear perturbation stability directly in `𝓕^p_φ` -/

/-- **Lemma 6 (pp. 261–262, repaired nonlinear stability directly in `𝓕^p_φ`, NOTEBOOK N-19):**
If `Γ` is interpolating for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then there exist `δ > 0` and `C : ℝ≥0` such
that any perturbation `e : Γ → ℂ` with `dist (e γ) γ < δ` for all `γ ∈ Γ` is injective and yields
an interpolating sequence `Set.range e` for `𝓕^p_φ` with `interpConst φ p (Set.range e) ≤ C`. -/
theorem lemma6 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) :
    ∃ (δ : ℝ) (C : ℝ≥0), 0 < δ ∧ 0 < C ∧ ∀ e : Γ → ℂ, (∀ γ : Γ, dist (e γ) γ < δ) →
      Function.Injective e ∧ IsInterpolating φ p (Set.range e) ∧
        interpConst φ p (Set.range e) ≤ C := by
  classical
  have hM_pos : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, _, _⟩ := exists_smooth_mollification hφ one_pos
  have hsub_bd : ∀ z, |ψ z - φ z| ≤ M := fun z ↦ by
    rw [abs_of_nonneg (hψ_sub z).1]
    simpa using (hψ_sub z).2
  have hsub_bd' : ∀ z, |φ z - ψ z| ≤ M := fun z ↦ by rw [abs_sub_comm]; exact hsub_bd z
  have hψ_bw := isBoundedLapWeight_of_contDiff (hψ_cd.of_le (by norm_num)) hφ.hm hφ.hmM hψ_lap
  have hI_ψ : IsInterpolating ψ p Γ :=
    (isInterpolating_iff_of_abs_sub_le hφ.subharmonic.continuous.measurable
      hψ_cd.continuous.measurable hsub_bd' p Γ).mp hI
  obtain ⟨η, hη, hsep⟩ := prop3 hψ_bw hp hI_ψ
  have hIψ_lt : interpConst ψ p Γ < ∞ := interpConst_lt_top hψ_bw hp hI_ψ
  set M₀ : ℝ := (interpConst ψ p Γ).toReal + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hI_lt_M₀ : interpConst ψ p Γ < ENNReal.ofReal M₀ := by
    rw [← ENNReal.ofReal_toReal hIψ_lt.ne]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr (by linarith)
  have hlap_abs : ∀ z, |paperLap ψ z| ≤ M := fun z ↦
    abs_le.mpr ⟨by linarith [(hψ_lap z).1, hφ.hm, hM_pos], (hψ_lap z).2⟩
  obtain ⟨C_loc, hC_loc, hloc, hh_re, hh_bd⟩ :=
    exists_local_phase_family hM_pos (hψ_cd.of_le (by norm_num)) hlap_abs Γ
  set C₃ : ℝ := C_loc * ovConst η
  have hC₃ : 0 < C₃ := mul_pos hC_loc (zero_lt_one.trans_le (one_le_ovConst η))
  set K₀ : ℝ := M₀ * Real.exp (96 * M)
  have hK₀ : 0 < K₀ := by positivity
  set δ : ℝ := min (1 / 2) (min (η / 4) (1 / (2 * C₃ * K₀)))
  have hδ : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eta : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_contr : C₃ * δ * K₀ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * C₃ * K₀) := (min_le_right _ _).trans (min_le_right _ _)
    calc C₃ * δ * K₀ ≤ C₃ * (1 / (2 * C₃ * K₀)) * K₀ := by gcongr
      _ = 1 / 2 := by field_simp
  set C : ℝ≥0 := Real.toNNReal (Real.exp (2 * M) * (2 * K₀))
  have hC_pos : 0 < C := Real.lt_toNNReal_iff_coe_lt.mpr (by positivity)
  refine ⟨δ, C, hδ, hC_pos, fun e he ↦ ?_⟩
  have he_inj : Function.Injective e := injective_of_dist_lt hη hsep hδ_eta he
  refine ⟨he_inj, ?_⟩
  have hstep := exists_contraction_step hM₀_pos hp hI_lt_M₀ he_inj hh_re
    (fun γ ↦ (he γ).trans (by linarith)) (θ := C₃ * δ) (by positivity)
    (fun f hf ↦ perturbation_error_le hψ_cd.continuous hC_loc hη hsep hh_bd hp hδ hδ_half he hf)
    hδ_contr
  have hmem_sInf : (C : ℝ≥0∞) ∈ {M : ℝ≥0∞ | ∀ a : ℂ → ℂ, seqNorm φ p (Set.range e) a < ∞ →
      ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ w ∈ Set.range e, f w = a w) ∧
        fockNorm φ p f ≤ M * seqNorm φ p (Set.range e) a} := fun a ha ↦
    interpolant_of_comparable hφ.subharmonic.continuous.measurable hψ_cd.continuous.measurable
      hsub_bd hsub_bd' p (by positivity)
      (fun a' ha' ↦ exists_interpolant_of_contraction_step hψ_bw hp hK₀.le hstep a' ha') a ha
  exact ⟨fun a ha ↦ let ⟨f, hf, hfa, _⟩ := hmem_sInf a ha; ⟨f, hf, hfa⟩, sInf_le hmem_sInf⟩

/-! ### Lemma 7: Adding a point in `𝓕^p_{φ + ε|z - γ|²}` -/

/-- Uniform single-point vanishing function (proof of Lemma 7, p. 262): the constant `K` depends
only on `(φ, p, η, C₀, δ)`, uniformly across all `η`-separated sets `Γ'` with
`interpConst φ p Γ' ≤ C₀` and all `γ` at distance `≥ δ` from `Γ'`. -/
theorem lemma7_function_uniform {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (C₀ : ℝ≥0) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (Γ' : Set ℂ),
      (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → η ≤ dist a b) →
      interpConst φ p Γ' ≤ C₀ →
      ∀ (γ : ℂ), (∀ γ' ∈ Γ', δ ≤ dist γ γ') →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ f : ℂ → ℂ,
          MemFock (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p f ∧
          f γ = (Real.exp (φ γ) : ℂ) ∧
          (∀ γ' ∈ Γ', f γ' = 0) ∧
          fockNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p f ≤
            K * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C_pk, hC_pk, hpeak⟩ := exists_uniform_peak hφ hp
  obtain ⟨C_PP, hC_PP, hPP⟩ := exists_seqNorm_le_fockNorm hφ hp hη
  have hC_PP0 : 0 < C_PP := zero_lt_one.trans_le hC_PP
  set C_h : ℝ := ((C₀ : ℝ) + 1) * δ⁻¹ * C_PP * (C_pk : ℝ)
  have hC_h : 0 < C_h := by positivity
  set K : ℝ≥0 := Real.toNNReal ((C_pk : ℝ) + C_h)
  have hK : 0 < K := Real.lt_toNNReal_iff_coe_lt.mpr (by positivity)
  refine ⟨K, hK, fun Γ' hsep hC₀ γ hγ_dist ε hε hε1 ↦ ?_⟩
  obtain ⟨g, hg, hgγ, hg_norm⟩ := hpeak γ
  set a : ℂ → ℂ := fun z ↦ if z = γ then 0 else g z / (z - γ)
  have ha_le : seqNorm φ p Γ' a ≤ ENNReal.ofReal δ⁻¹ * seqNorm φ p Γ' g :=
    seqNorm_div_sub_le hp hδ hγ_dist g
  have ha_fin : seqNorm φ p Γ' a < ∞ := by
    refine ha_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (hPP Γ' hsep g hg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2)
  have hlt_C01 : interpConst φ p Γ' < (C₀ : ℝ≥0∞) + 1 :=
    hC₀.trans_lt (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero)
  obtain ⟨h, hh, hhΓ', hh_norm⟩ := mem_interpConst_set_of_lt hlt_C01 a ha_fin
  have hh_norm_le : fockNorm φ p h ≤ ENNReal.ofReal C_h := by
    calc fockNorm φ p h
        ≤ ((C₀ : ℝ≥0∞) + 1) * seqNorm φ p Γ' a := hh_norm
      _ ≤ ((C₀ : ℝ≥0∞) + 1) * (ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal C_PP * C_pk)) := by
          gcongr
          exact ha_le.trans (mul_le_mul_of_nonneg_left
            ((hPP Γ' hsep g hg).trans (mul_le_mul_of_nonneg_left hg_norm zero_le)) zero_le)
      _ = ENNReal.ofReal C_h := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal (p := C₀),
            ← ENNReal.ofReal_coe_nnreal (p := C_pk), ← ENNReal.ofReal_add C₀.coe_nonneg zero_le_one,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [C_h]; ring
  have hf_diff : Differentiable ℂ (fun z ↦ g z - (z - γ) * h z) :=
    hg.1.sub ((differentiable_id.sub_const γ).mul hh.1)
  have hf_norm : fockNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (fun z ↦ g z - (z - γ) * h z) ≤
      K * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
    refine (fockNorm_sub_mul_le hφ.subharmonic.continuous hp hε hε1 γ hg hh.1
      (C_g := C_pk) C_pk.coe_nonneg (hg_norm.trans_eq ENNReal.ofReal_coe_nnreal.symm)
      hh_norm_le).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine ⟨fun z ↦ g z - (z - γ) * h z, ⟨hf_diff, hf_norm.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩, by simp [hgγ],
    fun γ' hγ' ↦ ?_, hf_norm⟩
  have hd : δ ≤ dist γ γ' := hγ_dist γ' hγ'
  have hne : γ' ≠ γ := fun h_eq ↦ by linarith [show dist γ γ' = 0 by simp [h_eq]]
  have hsub_ne : γ' - γ ≠ 0 := sub_ne_zero.mpr hne
  simp [hhΓ' γ' hγ', a, hne, mul_div_cancel₀ _ hsub_ne]

private lemma fockNorm_mul_exp_shift {ψ ψ_tilde : ℂ → ℝ} {E : ℂ → ℂ}
    (hE_cont : Continuous E) (hψc : Continuous ψ) (hψtc : Continuous ψ_tilde)
    (hE_norm : ∀ z : ℂ, ‖E z‖ = Real.exp (ψ z - ψ_tilde z))
    (p : ℝ≥0∞) {F : ℂ → ℂ} (hF : Continuous F) :
    fockNorm ψ p (fun z ↦ E z * F z) = fockNorm ψ_tilde p F := by
  have hpt0 : ∀ z : ℂ, ‖E z * F z‖ * Real.exp (-ψ z) = ‖F z‖ * Real.exp (-ψ_tilde z) := by
    intro z
    rw [norm_mul, hE_norm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  by_cases hp' : p = ∞
  · simp only [fockNorm, hp', ↓reduceIte, hpt0]
  · simp only [fockNorm, hp', ↓reduceIte]
    have hnorm_eq : ∀ z : ℂ,
        ‖E z * F z * (Real.exp (-ψ z) : ℂ)‖ = ‖F z * (Real.exp (-ψ_tilde z) : ℂ)‖ := fun z ↦ by
      calc ‖E z * F z * (Real.exp (-ψ z) : ℂ)‖
          = ‖E z * F z‖ * Real.exp (-ψ z) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ = ‖F z‖ * Real.exp (-ψ_tilde z) := hpt0 z
        _ = ‖F z * (Real.exp (-ψ_tilde z) : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine eLpNorm_congr_eNorm_ae
      (((hE_cont.mul hF).mul (Complex.continuous_ofReal.comp hψc.neg.rexp)).aestronglyMeasurable)
      ((hF.mul (Complex.continuous_ofReal.comp hψtc.neg.rexp)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [← ofReal_norm, ← ofReal_norm, hnorm_eq z])

/-- **Lemma 7 (p. 262, corrected `0 < ε ≤ 1`, NOTEBOOK N-20):** If `Γ` is interpolating for `𝓕^p_φ`
and `dist γ γ' ≥ δ > 0` for all `γ' ∈ Γ`, then for `0 < ε ≤ 1`, `Γ ∪ {γ}` is interpolating for
`𝓕^p_{φ + ε|z - γ|²}` with interpolation constant at most `K / ε^{3/2}`. -/
theorem lemma7 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hI : IsInterpolating φ p Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (γ : ℂ), (∀ γ' ∈ Γ, δ ≤ dist γ γ') →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        IsInterpolating (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (insert γ Γ) ∧
        interpConst (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (insert γ Γ) ≤
          K * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨η, hη, hsep⟩ := prop3 hφ hp hI
  have hI_lt : interpConst φ p Γ < ∞ := interpConst_lt_top hφ hp hI
  set C₀ : ℝ≥0 := (interpConst φ p Γ).toNNReal
  have hC₀ : interpConst φ p Γ ≤ C₀ := by rw [ENNReal.coe_toNNReal hI_lt.ne]
  obtain ⟨K₇, _hK₇, hfn7⟩ := lemma7_function_uniform hφ hp hη hδ C₀
  obtain ⟨K₅, hK₅, hlin5⟩ := lemma5 hφ hp hI
  have hM_pos : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨C₁, hC₁, hpt1⟩ := lemma1_pointwise (M + 1) (by linarith)
  set K : ℝ≥0 := K₅ + (1 + Real.toNNReal C₁ * K₅) * K₇
  have hK : 0 < K := add_pos_of_pos_of_nonneg hK₅ zero_le
  refine ⟨K, hK, fun γ hγ_dist ε hε hε1 ↦ ?_⟩
  set ψ : ℂ → ℝ := fun z ↦ φ z + ε * ‖z - γ‖ ^ 2
  set ψ_tilde : ℂ → ℝ := fun z ↦ φ z + ε * ‖z‖ ^ 2
  have hbw_eps := isBoundedLapWeight_add_quadratic hφ hε.le
  have hbw_M1 : IsBoundedLapWeight ψ_tilde (μ + ENNReal.ofReal ε • volume) (m + ε) (M + 1) := by
    refine ⟨hbw_eps.subharmonic, hbw_eps.hm, hbw_eps.hmM.trans (by linarith),
      hbw_eps.measure_ge, fun E hE ↦ ?_⟩
    exact (hbw_eps.measure_le E hE).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le)
  obtain ⟨L, _, _, _, hL⟩ := hlin5 p hp ε hε hε1
  obtain ⟨f₀, hf₀, hf₀γ, hf₀Γ, hf₀_norm⟩ := hfn7 Γ hsep hC₀ γ hγ_dist ε hε hε1
  let E : ℂ → ℂ := fun z ↦ Complex.exp ((ε : ℂ) * (-2 * conj γ * z + ((‖γ‖ ^ 2 : ℝ) : ℂ)))
  have hE_diff : Differentiable ℂ E :=
    (((differentiable_id.const_mul (-2 * conj γ)).add_const _).const_mul _).cexp
  have hE_inv_diff : Differentiable ℂ (fun z ↦ (E z)⁻¹) :=
    hE_diff.inv fun z ↦ Complex.exp_ne_zero _
  have hE_norm : ∀ z : ℂ, ‖E z‖ = Real.exp (ψ z - ψ_tilde z) := by
    intro z
    rw [Complex.norm_exp]
    congr 1
    have hnorm : ‖z - γ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj γ * z).re + ‖γ‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re,
        conj_re, conj_im, neg_mul, sub_neg_eq_add]
      ring
    have hre_E : ((ε : ℂ) * (-2 * conj γ * z + ((‖γ‖ ^ 2 : ℝ) : ℂ))).re =
        ε * (-2 * (conj γ * z).re + ‖γ‖ ^ 2) := by
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, ofReal_re, mul_assoc,
        Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hre_E]
    dsimp only [ψ, ψ_tilde]
    rw [hnorm]
    ring
  have hE_inv_norm : ∀ z : ℂ, ‖(E z)⁻¹‖ = Real.exp (ψ_tilde z - ψ z) := by
    intro z
    rw [norm_inv, hE_norm, ← Real.exp_neg, neg_sub]
  have hψc : Continuous ψ := hφ.subharmonic.continuous.add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hψtc : Continuous ψ_tilde := hφ.subharmonic.continuous.add
    (continuous_const.mul (continuous_norm.pow 2))
  have hE_fock : ∀ F : ℂ → ℂ, Continuous F →
      fockNorm ψ p (fun z ↦ E z * F z) = fockNorm ψ_tilde p F := fun _ hF ↦
    fockNorm_mul_exp_shift hE_diff.continuous hψc hψtc hE_norm p hF
  have hE_seq : ∀ a : ℂ → ℂ, seqNorm ψ_tilde p Γ (fun z ↦ (E z)⁻¹ * a z) = seqNorm ψ p Γ a := by
    intro a
    have hpt_eq : ∀ γ' : ℂ,
        ‖(E γ')⁻¹ * a γ'‖ * Real.exp (-ψ_tilde γ') = ‖a γ'‖ * Real.exp (-ψ γ') := fun γ' ↦ by
      rw [norm_mul, hE_inv_norm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2; ring
    by_cases hp' : p = ∞
    · simp only [seqNorm, hp', ↓reduceIte]
      exact iSup_congr fun γ' ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal (hpt_eq γ')
    · simp only [seqNorm, hp', ↓reduceIte]
      exact congrArg (· ^ (1 / p.toReal))
        (tsum_congr fun γ' ↦ congrArg (· ^ p.toReal) (congrArg ENNReal.ofReal (hpt_eq γ')))
  have hmem_sInf : (K : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) ∈
      {M : ℝ≥0∞ | ∀ a : ℂ → ℂ, seqNorm ψ p (insert γ Γ) a < ∞ →
        ∃ f : ℂ → ℂ, MemFock ψ p f ∧ (∀ w ∈ insert γ Γ, f w = a w) ∧
          fockNorm ψ p f ≤ M * seqNorm ψ p (insert γ Γ) a} := by
    intro a ha
    let b : ℂ → ℂ := fun z ↦ (E z)⁻¹ * a z
    have hb_eq : seqNorm ψ_tilde p Γ b ≤ seqNorm ψ p (insert γ Γ) a := by
      rw [hE_seq]
      exact seqNorm_mono hp (subset_insert γ Γ) a
    have hb_fin : seqNorm ψ_tilde p Γ b < ∞ := hb_eq.trans_lt ha
    obtain ⟨hF₁, hF₁_Γ, hF₁_norm⟩ := hL b hb_fin
    let F₁ : ℂ → ℂ := L b
    let f₁ : ℂ → ℂ := fun z ↦ E z * F₁ z
    have hf₁_diff : Differentiable ℂ f₁ := hE_diff.mul hF₁.1
    have hf₁_norm : fockNorm ψ p f₁ ≤
        ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞) * seqNorm ψ p (insert γ Γ) a := by
      rw [show f₁ = fun z ↦ E z * F₁ z from rfl, hE_fock F₁ hF₁.1.continuous]
      exact hF₁_norm.trans (mul_le_mul_of_nonneg_left hb_eq zero_le)
    have hf₁_mem : MemFock ψ p f₁ :=
      ⟨hf₁_diff, hf₁_norm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)⟩
    have hf₁_Γ : ∀ γ' ∈ Γ, f₁ γ' = a γ' := fun γ' hγ' ↦ by
      dsimp [f₁, F₁]
      rw [hF₁_Γ γ' hγ']
      dsimp [b]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    have hψγ : ψ γ = φ γ := by simp [ψ]
    have hf₁γ_le : ENNReal.ofReal (‖f₁ γ‖ * Real.exp (-φ γ)) ≤
        ENNReal.ofReal C₁ * ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞) *
          seqNorm ψ p (insert γ Γ) a := by
      have heq : ‖f₁ γ‖ * Real.exp (-φ γ) = ‖F₁ γ‖ * Real.exp (-ψ_tilde γ) := by
        rw [← hψγ]
        dsimp [f₁]
        rw [norm_mul, hE_norm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq, mul_assoc]
      refine (hpt1 ψ_tilde _ (m + ε) hbw_M1 p hp F₁ hF₁ γ).trans ?_
      exact mul_le_mul_of_nonneg_left (hF₁_norm.trans (mul_le_mul_of_nonneg_left hb_eq zero_le))
        zero_le
    have haγ_le : ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ≤ seqNorm ψ p (insert γ Γ) a := by
      rw [← hψγ]
      exact seqNorm_apply_le hp a (mem_insert γ Γ)
    let c : ℂ := (a γ - f₁ γ) * (Real.exp (-φ γ) : ℂ)
    let f : ℂ → ℂ := fun z ↦ f₁ z + c * f₀ z
    have hf_diff : Differentiable ℂ f := hf₁_diff.add (hf₀.1.const_mul c)
    have hf_interp : ∀ w ∈ insert γ Γ, f w = a w := by
      intro w hw
      rcases mem_insert_iff.mp hw with rfl | hwΓ
      · simp only [f, c, hf₀γ, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]
        ring
      · simp [f, hf₁_Γ w hwΓ, hf₀Γ w hwΓ]
    have hc_le : ENNReal.ofReal ‖c‖ ≤
        (1 + ENNReal.ofReal C₁ * ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞)) *
          seqNorm ψ p (insert γ Γ) a := by
      have hc_norm : ‖c‖ ≤ ‖a γ‖ * Real.exp (-φ γ) + ‖f₁ γ‖ * Real.exp (-φ γ) := by
        dsimp [c]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
      calc ENNReal.ofReal ‖c‖
          ≤ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ) + ‖f₁ γ‖ * Real.exp (-φ γ)) :=
            ENNReal.ofReal_le_ofReal hc_norm
        _ = ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) +
              ENNReal.ofReal (‖f₁ γ‖ * Real.exp (-φ γ)) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
        _ ≤ 1 * seqNorm ψ p (insert γ Γ) a +
              ENNReal.ofReal C₁ * ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞) *
                seqNorm ψ p (insert γ Γ) a := by
            rw [one_mul]; exact add_le_add haγ_le hf₁γ_le
        _ = (1 + ENNReal.ofReal C₁ * ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞)) *
              seqNorm ψ p (insert γ Γ) a := by ring
    have hε_inv_le : ENNReal.ofReal ε⁻¹ ≤ ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
    have h1_le_inv : (1 : ℝ≥0∞) ≤ ((Real.toNNReal ε)⁻¹ : ℝ≥0∞) := by
      rw [← ENNReal.coe_inv (Real.toNNReal_pos.mpr hε).ne', ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_inv, Real.coe_toNNReal _ hε.le]
      exact ENNReal.one_le_ofReal.mpr (one_le_inv₀ hε |>.mpr hε1)
    have hε_inv_eq : ((Real.toNNReal ε)⁻¹ : ℝ≥0∞) = ENNReal.ofReal ε⁻¹ := by
      rw [← ENNReal.coe_inv (Real.toNNReal_pos.mpr hε).ne', ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_inv, Real.coe_toNNReal _ hε.le]
    have hε_mul : ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) =
        ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one, ← Real.rpow_add hε]
      norm_num
    have hf₀_term : fockNorm ψ p (c • f₀) ≤
        ((1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) *
          seqNorm ψ p (insert γ Γ) a := by
      have hC₁_coe : ENNReal.ofReal C₁ = (Real.toNNReal C₁ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC₁.le]
      rw [fockNorm_smul]
      calc ENNReal.ofReal ‖c‖ * fockNorm ψ p f₀
          ≤ ((1 + ENNReal.ofReal C₁ * ((K₅ * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞)) *
              seqNorm ψ p (insert γ Γ) a) * (K₇ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul hc_le hf₀_norm zero_le zero_le
        _ ≤ ((1 * ((Real.toNNReal ε)⁻¹ : ℝ≥0∞) +
                Real.toNNReal C₁ * K₅ * ((Real.toNNReal ε)⁻¹ : ℝ≥0∞)) *
              seqNorm ψ p (insert γ Γ) a) * (K₇ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) := by
            rw [hC₁_coe, ENNReal.coe_mul, ENNReal.coe_inv (Real.toNNReal_pos.mpr hε).ne',
              ← mul_assoc (Real.toNNReal C₁ : ℝ≥0∞)]
            gcongr
            simpa using h1_le_inv
        _ = ((1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0∞) *
              (ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) *
              seqNorm ψ p (insert γ Γ) a := by
            rw [hε_inv_eq]
            ring
        _ = ((1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) *
              seqNorm ψ p (insert γ Γ) a := by rw [hε_mul]
    have hf₁_term : fockNorm ψ p f₁ ≤
        (K₅ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * seqNorm ψ p (insert γ Γ) a := by
      refine hf₁_norm.trans ?_
      rw [ENNReal.coe_mul, ENNReal.coe_inv (Real.toNNReal_pos.mpr hε).ne', hε_inv_eq]
      gcongr
    have hf_norm : fockNorm ψ p f ≤
        (K : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * seqNorm ψ p (insert γ Γ) a := by
      have heq : f = f₁ + c • f₀ := rfl
      calc fockNorm ψ p f
          ≤ fockNorm ψ p f₁ + fockNorm ψ p (c • f₀) := by rw [heq]; exact fockNorm_add_le ψ hp _ _
        _ ≤ (K₅ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * seqNorm ψ p (insert γ Γ) a +
              ((1 + Real.toNNReal C₁ * K₅) * K₇ : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) *
                seqNorm ψ p (insert γ Γ) a := add_le_add hf₁_term hf₀_term
        _ = (K : ℝ≥0∞) * ENNReal.ofReal (ε ^ (-(3 / 2 : ℝ))) * seqNorm ψ p (insert γ Γ) a := by
            rw [show (K : ℝ≥0∞) = K₅ + (1 + Real.toNNReal C₁ * K₅) * K₇ from rfl]
            ring
    exact ⟨f, ⟨hf_diff, hf_norm.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) ha)⟩, hf_interp, hf_norm⟩
  exact ⟨fun a ha ↦ let ⟨f, hf, hfa, _⟩ := hmem_sInf a ha; ⟨f, hf, hfa⟩, sInf_le hmem_sInf⟩

end BD
