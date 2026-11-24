import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# Auxiliary proof of Theorem A (`BeurlingDensity.BergmanAndDbar.TheoremAAux`)

Proves `theoremA_aux` (`‖u e^{-φ}‖_p ≤ C ‖f e^{-φ}‖_p` for `1 ≤ p ≤ ∞`) via smooth reduction
(`exists_smooth_mollification`), unit-square lattice partition with local Cauchy transforms
(`BOC.cauchyTransform`), Delin–Berndtsson decay (`delin_berndtsson_decay_aux`), pointwise bounds
(`exists_local_pointwise_bound`, `BOC.norm_cauchyTransform_le`), and Young/Schur summation.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### General `L¹`, `L^p`, Hölder, and weak `∂̄` helpers -/

private lemma contDiff_of_contDiffOn_of_tsupport_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F}
    (hf : ContDiffOn ℝ n f Ω) (hs : tsupport f ⊆ Ω) : ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ Ω
  · exact hf.contDiffAt (hΩ.mem_nhds hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hs h))

private lemma isWeakDbarSol_congr_ae {u u' g : ℂ → ℂ} (hu : IsWeakDbarSol univ u g)
    (hae : u' =ᵐ[volume] u) : IsWeakDbarSol univ u' g := by
  refine ⟨fun x hx ↦ ?_, hu.2.1, fun α hα hαc hs ↦ ?_⟩
  · obtain ⟨s, hs_nhds, hs_int⟩ := hu.1 x hx
    exact ⟨s, hs_nhds, hs_int.congr (ae_restrict_of_ae hae.symm)⟩
  · rw [← hu.2.2 α hα hαc hs]
    exact integral_congr_ae (hae.mono fun _ hz ↦ by dsimp only; rw [hz])

private lemma isWeakDbarSol_cauchyTransform_of_integrable {F : ℂ → ℂ} (hF : Integrable F) :
    IsWeakDbarSol univ (BOC.cauchyTransform F) F := by
  have hloc : LocallyIntegrableOn (BOC.cauchyTransform F) univ := by
    refine LocallyIntegrable.locallyIntegrableOn (fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩)
      univ
    have hμ_fin : volume (ball x 1) < ∞ := measure_ball_lt_top
    have hK_meas : Measurable (fun p : ℂ × ℂ ↦ (ball x 1).indicator (fun _ ↦ (1 : ℂ)) p.2) :=
      (measurable_const.indicator measurableSet_ball).comp measurable_snd
    have hH_meas : AEStronglyMeasurable
        (fun p : ℂ × ℂ ↦ F p.1 * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) p.2 / (p.2 - p.1))
        (volume.prod volume) := by
      simp_rw [div_eq_mul_inv]
      exact (hF.aestronglyMeasurable.comp_fst.mul hK_meas.aestronglyMeasurable).mul
        (measurable_snd.sub measurable_fst).inv.aestronglyMeasurable
    have hH_int : Integrable
        (fun p : ℂ × ℂ ↦ F p.1 * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) p.2 / (p.2 - p.1))
        (volume.prod volume) := by
      refine ⟨hH_meas, ?_⟩
      have hinner : ∀ z : ℂ, ∫⁻ w : ℂ,
          ‖F z * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) w / (w - z)‖ₑ ≤
          ‖F z‖ₑ * (ENNReal.ofReal (2 * Real.pi) + volume (ball x 1)) := fun z ↦ by
        calc ∫⁻ w, ‖F z * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) w / (w - z)‖ₑ
            = ∫⁻ w in ball x 1, ‖F z‖ₑ * ENNReal.ofReal ‖w - z‖⁻¹ := by
              rw [← lintegral_indicator measurableSet_ball]
              refine lintegral_congr fun w ↦ ?_
              by_cases hw : w ∈ ball x 1
              · simp [hw, div_eq_mul_inv, ← ofReal_norm, norm_inv]
              · simp [hw]
          _ = ‖F z‖ₑ * ∫⁻ w in ball x 1, ENNReal.ofReal ‖w - z‖⁻¹ :=
              lintegral_const_mul' _ _ eNorm_ne_top
          _ ≤ ‖F z‖ₑ * (ENNReal.ofReal (2 * Real.pi) + volume (ball x 1)) := by
              gcongr; exact BOC.lintegral_inv_norm_sub_le_of_set (ball x 1) z
      calc ∫⁻ p : ℂ × ℂ,
            ‖F p.1 * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) p.2 / (p.2 - p.1)‖ₑ
            ∂(volume.prod volume)
          ≤ ∫⁻ z : ℂ, ∫⁻ w : ℂ,
              ‖F z * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) w / (w - z)‖ₑ := lintegral_prod_le _
        _ ≤ ∫⁻ z : ℂ, ‖F z‖ₑ * (ENNReal.ofReal (2 * Real.pi) + volume (ball x 1)) :=
            lintegral_mono hinner
        _ = (∫⁻ z : ℂ, ‖F z‖ₑ) * (ENNReal.ofReal (2 * Real.pi) + volume (ball x 1)) :=
            lintegral_mul_const' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hμ_fin.ne⟩)
        _ < ∞ := ENNReal.mul_lt_top hF.2 (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hμ_fin⟩)
    exact (hH_int.integral_prod_right.integrableOn.congr_fun
      (fun w hw ↦ by simp only [indicator_of_mem hw, mul_one]) measurableSet_ball).const_mul
      (1 / Real.pi : ℂ)
  refine ⟨hloc, hF.locallyIntegrable.locallyIntegrableOn _, fun α hα hαc _ ↦ ?_⟩
  have hα1 : ContDiff ℝ 1 α := BOC.contDiff_one_of_top hα
  have hcomm := BOC.integral_mul_cauchyTransform_comm hF (BOC.continuous_dbar hα1)
    (BOC.hasCompactSupport_dbar hαc)
  simp_rw [dbar_eq_boc_dbar, mul_comm (BOC.cauchyTransform F _), hcomm, BOC.pompeiu hα1 hαc]

private lemma lintegral_eNorm_lt_top_of_eLpNorm_lt_top {μ : Measure ℂ} (hμ : μ univ < ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g μ)
    (hgp : eLpNorm g p μ < ∞) : ∫⁻ z, ‖g z‖ₑ ∂μ < ∞ := by
  by_cases hp_inf : p = ∞
  · subst hp_inf
    rw [eLpNorm_exponent_top hg, eLpNormEssSup_eq_essSup_eNorm] at hgp
    exact ((lintegral_mono_ae ae_le_essSup).trans_eq (lintegral_const _)).trans_lt
      (ENNReal.mul_lt_top hgp hμ)
  · have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg (μ := μ)
    rw [eLpNorm_one_eq_lintegral_eNorm hg, ENNReal.toReal_one, div_one] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top hgp (ENNReal.rpow_lt_top_of_nonneg
      (sub_nonneg.mpr (div_le_one_of_le₀ (ENNReal.toReal_mono hp_inf hp) (by positivity))) hμ.ne))

private lemma eLpNorm_one_le_eLpNorm_of_measure_le_one {μ : Measure ℂ} (hμ : μ univ ≤ 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ z, ‖g z‖ₑ ∂μ ≤ eLpNorm g p μ := by
  by_cases hp_inf : p = ∞
  · subst hp_inf
    rw [eLpNorm_exponent_top hg, eLpNormEssSup_eq_essSup_eNorm]
    exact ((lintegral_mono_ae ae_le_essSup).trans_eq (lintegral_const _)).trans
      ((mul_le_mul_of_nonneg_left hμ zero_le).trans_eq (mul_one _))
  · have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg (μ := μ)
    rw [eLpNorm_one_eq_lintegral_eNorm hg, ENNReal.toReal_one, div_one] at hholder
    have hpow : μ univ ^ (1 - 1 / p.toReal) ≤ 1 := (ENNReal.rpow_le_rpow hμ
      (sub_nonneg.mpr (div_le_one_of_le₀ (ENNReal.toReal_mono hp_inf hp)
        (by positivity)))).trans_eq (ENNReal.one_rpow _)
    exact hholder.trans ((mul_le_mul_of_nonneg_left hpow zero_le).trans_eq (mul_one _))

private lemma integrableOn_compact_of_eLpNorm_mul_exp_lt_top {φ : ℂ → ℝ} (hφ : Continuous φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g volume)
    (hgp : eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) p volume < ∞)
    {K : Set ℂ} (hK : IsCompact K) : IntegrableOn g K := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ.rexp.continuousOn
  have hmeas_w : AEStronglyMeasurable (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) (volume.restrict K) :=
    (hg.mul (Complex.continuous_ofReal.comp hφ.neg.rexp).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have h1 : ∫⁻ z in K, ‖g z * (Real.exp (-φ z) : ℂ)‖ₑ < ∞ :=
    lintegral_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hK.measure_lt_top) hp hmeas_w
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hgp)
  refine ⟨hg.mono_measure Measure.restrict_le_self, ?_⟩
  have hle : ∫⁻ z in K, ‖g z‖ₑ ≤
      ENNReal.ofReal (max B 0) * ∫⁻ z in K, ‖g z * (Real.exp (-φ z) : ℂ)‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ fun z hz ↦ ?_)
    have hexp_le : Real.exp (φ z) ≤ max B 0 :=
      (by simpa [abs_of_pos (Real.exp_pos _)] using hB z hz : Real.exp (φ z) ≤ B).trans
        (le_max_left _ _)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_right B 0)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖g z‖ = ‖g z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ max B 0 * ‖g z * (Real.exp (-φ z) : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            mul_comm (max B 0)]
          gcongr
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)

private lemma locallyIntegrable_of_eLpNorm_mul_exp_lt_top {φ : ℂ → ℝ} (hφ : Continuous φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g volume)
    (hgp : eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) p volume < ∞) :
    LocallyIntegrableOn g univ :=
  LocallyIntegrable.locallyIntegrableOn (fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    integrableOn_compact_of_eLpNorm_mul_exp_lt_top hφ hp hg hgp (isCompact_closedBall x 1)⟩) univ

private lemma eLpNorm_two_le_of_sq_le {s : Set ℂ} {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict s)) {R : ℝ} (hR : 0 ≤ R)
    (hsq : ∫⁻ w in s, ‖g w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal R) :
    eLpNorm g 2 (volume.restrict s) ≤ ENNReal.ofReal (Real.sqrt R) := by
  have h1 : eLpNorm g 2 (volume.restrict s) ^ 2 ≤ ENNReal.ofReal R := by
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg,
      ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    mul_one_div_cancel (by norm_num), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hR (by norm_num), ← Real.sqrt_eq_rpow] at h2

private lemma lintegral_mul_rpow_le_of_one_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A B : α → ℝ≥0∞} (hA : AEMeasurable A ν) (hB : AEMeasurable B ν) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, A x * B x ∂ν) ^ q ≤ (∫⁻ x, A x ∂ν) ^ (q - 1) * ∫⁻ x, A x * B x ^ q ∂ν := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  · have hconj0 : Real.HolderConjugate q.conjExponent q :=
      (Real.HolderConjugate.conjExponent hq1).symm
    have hq'_eq : q.conjExponent = q / (q - 1) := by simp [Real.conjExponent]
    rw [hq'_eq] at hconj0
    set q' := q / (q - 1)
    have hfac : ∀ x, A x * B x = A x ^ (1 / q') * (A x ^ (1 / q) * B x) := fun x ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      simp_rw [one_div]; rw [hconj0.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj0
      (f := fun x ↦ A x ^ (1 / q')) (g := fun x ↦ A x ^ (1 / q) * B x)
      (hA.pow_const _) ((hA.pow_const _).mul hB)
    have hL1 : (∫⁻ x, (A x ^ (1 / q')) ^ q' ∂ν) ^ (1 / q') = (∫⁻ x, A x ∂ν) ^ (1 / q') := by
      congr 1; exact lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj0.ne_zero, ENNReal.rpow_one]
    have hL2 : (∫⁻ x, (A x ^ (1 / q) * B x) ^ q ∂ν) ^ (1 / q) =
        (∫⁻ x, A x * B x ^ q ∂ν) ^ (1 / q) := by
      congr 1; exact lintegral_congr fun x ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    simp_rw [hfac]; rw [hL1, hL2] at hhold
    have hr := ENNReal.rpow_le_rpow hhold hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hr
    rwa [show 1 / q' * q = q - 1 by simp only [q']; field_simp [hq0.ne', (sub_pos.mpr hq1).ne']]
      at hr

private lemma tsum_mul_rpow_le_of_one_le {ι : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (A B : ι → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑' k, A k * B k) ^ q ≤ (∑' k, A k) ^ (q - 1) * ∑' k, A k * B k ^ q := by
  have h := lintegral_mul_rpow_le_of_one_le (ν := Measure.count)
    (measurable_of_countable A).aemeasurable (measurable_of_countable B).aemeasurable hq
  rwa [lintegral_count, lintegral_count, lintegral_count] at h

private lemma young_eLpNorm_conv_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : ℂ → ℝ≥0∞} (hK : Measurable K) {g : ℂ → E} {f : ℂ → F}
    (hg : AEStronglyMeasurable g volume) (hf : AEStronglyMeasurable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₀ : ℝ≥0∞} (hc₀ : c₀ ≠ ∞)
    (hpt : ∀ z, ‖g z‖ₑ ≤ c₀ * ∫⁻ ζ, K (z - ζ) * ‖f ζ‖ₑ) :
    eLpNorm g p volume ≤ (c₀ * ∫⁻ u, K u) * eLpNorm f p volume := by
  set G₀ : ℂ → ℝ≥0∞ := hf.eNorm.mk (fun ζ ↦ ‖f ζ‖ₑ)
  have hG₀_meas : Measurable G₀ := hf.eNorm.measurable_mk
  have hG₀_ae : (fun ζ ↦ ‖f ζ‖ₑ) =ᵐ[volume] G₀ := hf.eNorm.ae_eq_mk
  have hsub : ∀ z : ℂ, MeasurePreserving (fun u : ℂ ↦ z - u) volume volume := fun z ↦ by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)
  have heq_conv : ∀ z : ℂ, ∫⁻ ζ, K (z - ζ) * ‖f ζ‖ₑ = ∫⁻ u, K u * G₀ (z - u) := fun z ↦ by
    calc ∫⁻ ζ, K (z - ζ) * ‖f ζ‖ₑ
        = ∫⁻ ζ, K (z - ζ) * G₀ ζ :=
          lintegral_congr_ae (hG₀_ae.mono fun ζ (hζ : ‖f ζ‖ₑ = G₀ ζ) ↦ by dsimp only; rw [hζ])
      _ = ∫⁻ u, K u * G₀ (z - u) := by
          rw [← lintegral_sub_left_eq_self (fun u ↦ K u * G₀ (z - u)) z]
          exact lintegral_congr fun ζ ↦ by rw [sub_sub_cancel]
  by_cases hp_inf : p = ∞
  · subst hp_inf
    rw [eLpNorm_exponent_top hg, eLpNorm_exponent_top hf,
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ (hpt z).trans ?_)
    rw [heq_conv z]
    have hGM : ∀ᵐ ζ ∂volume, G₀ ζ ≤ essSup (fun w ↦ ‖f w‖ₑ) volume := by
      filter_upwards [hG₀_ae, ae_le_essSup (f := fun w ↦ ‖f w‖ₑ)] with ζ h1 h2; rwa [← h1]
    have hconv_le : ∫⁻ u, K u * G₀ (z - u) ≤
        (∫⁻ u, K u) * essSup (fun w ↦ ‖f w‖ₑ) volume := by
      rw [← lintegral_mul_const _ hK]
      exact lintegral_mono_ae ((hsub z).quasiMeasurePreserving.ae hGM |>.mono fun _ hu ↦
        mul_le_mul_of_nonneg_left hu zero_le)
    exact (mul_le_mul_of_nonneg_left hconv_le zero_le).trans_eq (mul_assoc _ _ _).symm
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq : 1 ≤ p.toReal := ENNReal.toReal_mono hp_inf hp
    have hq0 : 0 < p.toReal := by linarith
    set q := p.toReal
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hf]
    have hG_pow : ∫⁻ ζ, ‖f ζ‖ₑ ^ q = ∫⁻ ζ, G₀ ζ ^ q :=
      lintegral_congr_ae (hG₀_ae.mono fun ζ hζ ↦ congrArg (· ^ q) hζ)
    have hm : Measurable fun p : ℂ × ℂ ↦ K p.2 * G₀ (p.1 - p.2) ^ q :=
      (hK.comp measurable_snd).mul ((hG₀_meas.comp (measurable_fst.sub measurable_snd)).pow_const q)
    have hconv_pow : ∫⁻ z, (∫⁻ u, K u * G₀ (z - u)) ^ q ≤ (∫⁻ u, K u) ^ q * ∫⁻ ζ, G₀ ζ ^ q := by
      calc ∫⁻ z, (∫⁻ u, K u * G₀ (z - u)) ^ q
          ≤ ∫⁻ z, (∫⁻ u, K u) ^ (q - 1) * ∫⁻ u, K u * G₀ (z - u) ^ q :=
            lintegral_mono fun z ↦ lintegral_mul_rpow_le_of_one_le hK.aemeasurable
              (hG₀_meas.comp (measurable_const.sub measurable_id)).aemeasurable hq
        _ = (∫⁻ u, K u) ^ (q - 1) * ∫⁻ z, ∫⁻ u, K u * G₀ (z - u) ^ q :=
            lintegral_const_mul _ hm.lintegral_prod_right'
        _ = (∫⁻ u, K u) ^ (q - 1) * ∫⁻ u, ∫⁻ z, K u * G₀ (z - u) ^ q := by
            congr 1; exact lintegral_lintegral_swap hm.aemeasurable
        _ = (∫⁻ u, K u) ^ (q - 1) * ((∫⁻ u, K u) * ∫⁻ ζ, G₀ ζ ^ q) := by
            congr 1
            have hinner : ∀ u, ∫⁻ z, K u * G₀ (z - u) ^ q = K u * ∫⁻ ζ, G₀ ζ ^ q := fun u ↦ by
              rw [lintegral_const_mul (K u) (show Measurable fun z ↦ G₀ (z - u) ^ q from
                (hG₀_meas.comp (measurable_sub_const u)).pow_const q)]
              congr 1
              simpa [Function.comp_def] using lintegral_sub_right_eq_self (fun ζ ↦ G₀ ζ ^ q) u
            simp_rw [hinner]; exact lintegral_mul_const _ hK
        _ = (∫⁻ u, K u) ^ q * ∫⁻ ζ, G₀ ζ ^ q := by
            rw [← mul_assoc]; congr 1; nth_rw 2 [← ENNReal.rpow_one (∫⁻ u, K u)]
            rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one, sub_add_cancel]
    have hpow : ∫⁻ z, ‖g z‖ₑ ^ q ≤ (c₀ * ∫⁻ u, K u) ^ q * ∫⁻ ζ, ‖f ζ‖ₑ ^ q := by
      calc ∫⁻ z, ‖g z‖ₑ ^ q
          ≤ ∫⁻ z, (c₀ * ∫⁻ u, K u * G₀ (z - u)) ^ q :=
            lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (by simpa only [heq_conv z] using hpt z)
              hq0.le
        _ = c₀ ^ q * ∫⁻ z, (∫⁻ u, K u * G₀ (z - u)) ^ q := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
            exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq0.le hc₀).ne
        _ ≤ c₀ ^ q * ((∫⁻ u, K u) ^ q * ∫⁻ ζ, G₀ ζ ^ q) := by gcongr
        _ = (c₀ * ∫⁻ u, K u) ^ q * ∫⁻ ζ, ‖f ζ‖ₑ ^ q := by
            rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, hG_pow]
    have hr := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hq0.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hr

/-! ### Unit-square lattice partition of `ℂ` -/

private def unitSquare (k : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (k.1 : ℝ) ≤ z.re ∧ z.re < k.1 + 1 ∧ (k.2 : ℝ) ≤ z.im ∧ z.im < k.2 + 1}

private def sqCenter (k : ℤ × ℤ) : ℂ := ⟨(k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2⟩

private lemma measurableSet_unitSquare (k : ℤ × ℤ) : MeasurableSet (unitSquare k) := by
  have heq : unitSquare k =
      (Complex.re ⁻¹' Ico (k.1 : ℝ) (k.1 + 1)) ∩ (Complex.im ⁻¹' Ico (k.2 : ℝ) (k.2 + 1)) := by
    ext z; simp [unitSquare, mem_Ico, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable)

private lemma pairwise_disjoint_unitSquare :
    Pairwise fun k₁ k₂ ↦ Disjoint (unitSquare k₁) (unitSquare k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂; apply hne
  exact Prod.ext
    ((Int.floor_eq_iff.mpr ⟨hz₁.1, hz₁.2.1⟩).symm.trans (Int.floor_eq_iff.mpr ⟨hz₂.1, hz₂.2.1⟩))
    ((Int.floor_eq_iff.mpr ⟨hz₁.2.2.1, hz₁.2.2.2⟩).symm.trans
      (Int.floor_eq_iff.mpr ⟨hz₂.2.2.1, hz₂.2.2.2⟩))

private lemma iUnion_unitSquare : (⋃ k : ℤ × ℤ, unitSquare k) = univ :=
  eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr ⟨(⌊z.re⌋, ⌊z.im⌋),
    Int.floor_le z.re, Int.lt_floor_add_one z.re, Int.floor_le z.im, Int.lt_floor_add_one z.im⟩

private lemma dist_lt_three_quarters_of_mem_unitSquare {k : ℤ × ℤ} {z : ℂ}
    (hz : z ∈ unitSquare k) : dist z (sqCenter k) < 3 / 4 := by
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.norm_def,
    Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  have hre : |(z - sqCenter k).re| ≤ 1 / 2 := by
    simpa [sqCenter] using abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  have him : |(z - sqCenter k).im| ≤ 1 / 2 := by
    simpa [sqCenter] using abs_le.mpr ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  have h1 : (z - sqCenter k).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h2 : (z - sqCenter k).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  nlinarith

private lemma volume_unitSquare (k : ℤ × ℤ) : volume (unitSquare k) = 1 := by
  let S : Set (ℝ × ℝ) := Ico (k.1 : ℝ) (k.1 + 1) ×ˢ Ico (k.2 : ℝ) (k.2 + 1)
  have hpre : Complex.measurableEquivRealProd ⁻¹' S = unitSquare k := by
    ext z; simp [S, unitSquare, mem_Ico, and_assoc]
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

private lemma tsum_exp_neg_mul_dist_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) ≤
      ENNReal.ofReal (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2)) := by
  have hterm : ∀ k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) ≤
      ENNReal.ofReal (Real.exp (3 / 4 * ε)) *
        ∫⁻ ζ in unitSquare k, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) := fun k ↦ by
    have hvol : ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) =
        ∫⁻ _ζ in unitSquare k, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) := by
      rw [setLIntegral_const, volume_unitSquare k, mul_one]
    rw [hvol, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' (measurableSet_unitSquare k) (ae_of_all _ fun ζ hζ ↦ ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    calc -ε * dist z (sqCenter k) = ε * (-dist z (sqCenter k)) := by ring
      _ ≤ ε * (3 / 4 - dist z ζ) := mul_le_mul_of_nonneg_left
          (by linarith [dist_triangle_right z ζ (sqCenter k),
            dist_lt_three_quarters_of_mem_unitSquare hζ]) hε.le
      _ = 3 / 4 * ε + -ε * dist z ζ := by ring
  have hiUnion : (∑' k : ℤ × ℤ, ∫⁻ ζ in unitSquare k, ENNReal.ofReal (Real.exp (-ε * dist z ζ))) =
      ∫⁻ ζ : ℂ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) := by
    rw [← lintegral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare,
      iUnion_unitSquare, Measure.restrict_univ]
  have hint_eq : ∫⁻ ζ : ℂ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) =
      ENNReal.ofReal (2 * Real.pi / ε ^ 2) := by
    simpa only [dist_comm] using lintegral_exp_neg_mul_dist z hε
  calc ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k)))
      ≤ ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (3 / 4 * ε)) *
          ∫⁻ ζ in unitSquare k, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.exp (3 / 4 * ε)) * ENNReal.ofReal (2 * Real.pi / ε ^ 2) := by
        rw [ENNReal.tsum_mul_left, hiUnion, hint_eq]
    _ = ENNReal.ofReal (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2)) :=
        (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-! ### Local cutoff, Cauchy transform piece, and Delin–Berndtsson correction -/

private def stdBump : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma stdBump_dbar_bound :
    ∃ B_χ : ℝ, 0 < B_χ ∧ ∀ z : ℂ, ‖dbar (fun w ↦ (stdBump w : ℂ)) z‖ ≤ B_χ := by
  let χ₀ : ℂ → ℂ := fun w ↦ (stdBump w : ℂ)
  have hχ₀ : ContDiff ℝ 1 χ₀ :=
    (Complex.ofRealCLM.contDiff.comp stdBump.contDiff).of_le (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := isCompact_closedBall (0 : ℂ) 2 |>.exists_bound_of_continuousOn
    (BOC.continuous_dbar hχ₀).continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : ℂ) 2
  · exact (hB z hz).trans (le_max_left _ _)
  · have hnot : z ∉ tsupport χ₀ := fun h ↦ hz <| by
      have ht : tsupport χ₀ ⊆ closedBall (0 : ℂ) 2 :=
        (tsupport_comp_subset Complex.ofReal_zero _).trans_eq stdBump.tsupport_eq
      exact ht h
    have hd : dbar χ₀ z = 0 := by
      rw [dbar_eq_boc_dbar, BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp hnot)]
      simp [BOC.dbar]
    simp only [χ₀] at hd; rw [hd, norm_zero]
    exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le

private def locCauchyKernel (u : ℂ) : ℝ≥0∞ :=
  (ball (0 : ℂ) 3).indicator (fun w ↦ ENNReal.ofReal ‖w‖⁻¹) u

private lemma measurable_locCauchyKernel : Measurable locCauchyKernel :=
  (ENNReal.continuous_ofReal.measurable.comp continuous_norm.measurable.inv).indicator
    measurableSet_ball

private lemma lintegral_locCauchyKernel :
    ∫⁻ u : ℂ, locCauchyKernel u = ENNReal.ofReal (6 * Real.pi) := by
  simp only [locCauchyKernel, lintegral_indicator measurableSet_ball]
  have h := BOC.lintegral_inv_norm_sub_ball (0 : ℂ) 3
  simp only [sub_zero] at h; rw [h]; ring_nf

private lemma build_local_v {M : ℝ} {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbounds : ∀ z, |paperLap φ z| ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hfp : eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞)
    {B_χ : ℝ} (hB_χ0 : 0 < B_χ) (hB_χ : ∀ z : ℂ, ‖dbar (fun w ↦ (stdBump w : ℂ)) z‖ ≤ B_χ)
    (k : ℤ × ℤ) :
    ∃ (v g h : ℂ → ℂ),
      AEStronglyMeasurable v volume ∧ Continuous g ∧
      (∀ z ∉ closedBall (sqCenter k) 2, g z = 0) ∧
      DifferentiableOn ℂ h (ball (sqCenter k) 5) ∧
      (∀ z ∈ ball (sqCenter k) 5, |φ z - φ (sqCenter k) - (h z).re| ≤ 480 * M) ∧
      IsWeakDbarSol univ v ((unitSquare k).indicator f - g) ∧
      (∀ z ∉ ball (sqCenter k) 2, v z = 0) ∧
      (∀ z, ‖g z‖ * Real.exp (-φ z) ≤ (4 / Real.pi * B_χ * Real.exp (2 * (480 * M))) *
        (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k))).toReal) ∧
      (∀ z, ‖v z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
        ENNReal.ofReal (Real.exp (2 * (480 * M)) / Real.pi) *
          ∫⁻ ζ in unitSquare k, locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ) := by
  set c := sqCenter k
  set K₀ := 480 * M
  obtain ⟨G, hGd, _, hGb⟩ := BOC.exists_local_holo_approx (φ := φ) (a := c) (R := 5) (R' := 6)
    (M := M) (by norm_num) (by norm_num) hφ.contDiffOn fun z _ ↦ by
      rw [← paperLap_eq_boc_lap]; exact hbounds z
  set h : ℂ → ℂ := fun w ↦ 2 * G w
  have hh : DifferentiableOn ℂ h (ball c 5) := hGd.const_mul 2
  have hhb : ∀ z ∈ ball c 5, |φ z - φ c - (h z).re| ≤ K₀ := fun z hz ↦ by
    simpa only [h, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      show (16 : ℝ) * M * 5 * 6 = K₀ by ring] using hGb z hz
  have hsq_sub_ball : unitSquare k ⊆ ball c (3 / 4) :=
    fun _ hz ↦ dist_lt_three_quarters_of_mem_unitSquare hz
  have hsq_sub_ball5 : unitSquare k ⊆ ball c 5 :=
    hsq_sub_ball.trans (ball_subset_ball (by norm_num))
  set fk : ℂ → ℂ := (unitSquare k).indicator f
  set F : ℂ → ℂ := (unitSquare k).indicator (fun ζ ↦ f ζ * Complex.exp (-h ζ))
  have hA_lt :
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k)) < ∞ :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hfp
  have hA1 : ∫⁻ ζ in unitSquare k, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ≤
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k)) :=
    eLpNorm_one_le_eLpNorm_of_measure_le_one (by simp [volume_unitSquare k]) hp
      ((hf.mul (Complex.continuous_ofReal.comp
        hφ.continuous.neg.rexp).aestronglyMeasurable).mono_measure Measure.restrict_le_self)
  have hF_meas : AEStronglyMeasurable F volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_unitSquare k)).mpr
      ((hf.mono_measure Measure.restrict_le_self).mul
        ((hh.neg.cexp.continuousOn.mono hsq_sub_ball5).aestronglyMeasurable
          (measurableSet_unitSquare k)))
  have hF_L1_le : ∫⁻ ζ, ‖F ζ‖ₑ ≤ ENNReal.ofReal (Real.exp (K₀ + φ c)) *
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k)) := by
    calc ∫⁻ ζ, ‖F ζ‖ₑ
        = ∫⁻ ζ in unitSquare k, ‖f ζ * Complex.exp (-h ζ)‖ₑ := by
          rw [← lintegral_indicator (measurableSet_unitSquare k)]
          exact lintegral_congr fun ζ ↦ by by_cases hζ : ζ ∈ unitSquare k <;> simp [F, hζ]
      _ ≤ ∫⁻ ζ in unitSquare k, ENNReal.ofReal (Real.exp (K₀ + φ c)) *
            ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := by
          refine setLIntegral_mono_ae' (measurableSet_unitSquare k) (ae_of_all _ fun ζ hζ ↦ ?_)
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hbd := (abs_le.mp (hhb ζ (hsq_sub_ball5 hζ))).2
          rw [norm_mul, Complex.norm_exp, neg_re, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp : Real.exp (-(h ζ).re) ≤ Real.exp (K₀ + φ c) * Real.exp (-φ ζ) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_eq (by ring)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  have hF_int : Integrable F :=
    ⟨hF_meas, hF_L1_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_lt)⟩
  let χ : ℂ → ℂ := fun z ↦ (stdBump (z - c) : ℂ)
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (Complex.ofRealCLM.contDiff.comp stdBump.contDiff).comp (contDiff_id.sub contDiff_const)
  have hχ_tsupp : tsupport χ ⊆ closedBall c 2 := closure_minimal (fun z hz ↦ by
    by_contra hz'; apply hz; rw [mem_closedBall, not_le, dist_eq_norm] at hz'
    simp [χ, stdBump.zero_of_le_dist (show stdBump.rOut ≤ dist (z - c) 0 by
      simpa [stdBump, dist_zero_right] using hz'.le)]) isClosed_closedBall
  have hχ_one : ∀ z ∈ closedBall c 1, χ z = 1 := fun z hz ↦ by
    simp [χ, stdBump.one_of_mem_closedBall
      (by simpa [stdBump, mem_closedBall, dist_eq_norm] using hz)]
  have hχ_norm : ∀ z, ‖χ z‖ ≤ 1 := fun z ↦ by
    simpa [χ, Real.norm_of_nonneg stdBump.nonneg] using stdBump.le_one
  let η : ℂ → ℂ := fun z ↦ χ z * Complex.exp (h z)
  have hη_tsupp : tsupport η ⊆ closedBall c 2 := tsupport_mul_subset_left.trans hχ_tsupp
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball
      (hχ_cd.contDiffOn.mul ((hh.cexp.contDiffOn isOpen_ball).restrict_scalars ℝ))
      (hη_tsupp.trans (closedBall_subset_ball (by norm_num)))
  have hη_dbar : ∀ z, dbar η z = dbar χ z * Complex.exp (h z) := fun z ↦ by
    by_cases hz : z ∈ ball c 5
    · have he_d : DifferentiableAt ℂ (fun w ↦ Complex.exp (h w)) z :=
        hh.cexp.differentiableAt (isOpen_ball.mem_nhds hz)
      rw [dbar_eq_boc_dbar, BOC.dbar_mul (hχ_cd.differentiable (by simp) z)
        (he_d.restrictScalars ℝ), BOC.dbar_eq_zero_of_differentiableAt he_d,
        mul_zero, add_zero, ← dbar_eq_boc_dbar]
    · have hz2 : z ∉ closedBall c 2 := fun h ↦ hz (closedBall_subset_ball (by norm_num) h)
      rw [dbar_eq_boc_dbar, dbar_eq_boc_dbar,
        BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz2 (hη_tsupp h)),
        BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz2 (hχ_tsupp h))]
      simp [BOC.dbar]
  have hdbar_η_zero_ball1 : ∀ z ∈ ball c 1, dbar η z = 0 := fun z hz ↦ by
    have hev : χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hχ_one w (ball_subset_closedBall hw)
    rw [hη_dbar z, dbar_eq_boc_dbar, BOC.dbar_congr hev]; simp [BOC.dbar]
  have hdbar_η_zero_out : ∀ z ∉ closedBall c 2, dbar η z = 0 := fun z hz ↦ by
    rw [dbar_eq_boc_dbar, BOC.dbar_congr
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (hη_tsupp h))]
    simp [BOC.dbar]
  let CF := BOC.cauchyTransform F
  let v : ℂ → ℂ := fun z ↦ η z * CF z
  let g : ℂ → ℂ := fun z ↦ -(dbar η z * CF z)
  have hCF_sol : IsWeakDbarSol univ CF F := isWeakDbarSol_cauchyTransform_of_integrable hF_int
  have hv_loc : LocallyIntegrableOn v univ := by
    rw [show v = fun z ↦ CF z * η z from by ext z; simp [v, mul_comm]]
    exact hCF_sol.1.mul_continuousOn hη_cd.continuous.continuousOn isClosed_univ.isLocallyClosed
  have hv_meas : AEStronglyMeasurable v volume := by
    rw [← Measure.restrict_univ (μ := volume)]; exact hv_loc.aestronglyMeasurable
  have hF_tsupp : tsupport F ⊆ closedBall c (3 / 4) := closure_minimal (fun z hz ↦ by
    by_contra hz'; apply hz
    simp [F, show z ∉ unitSquare k from fun h ↦ hz' (ball_subset_closedBall (hsq_sub_ball h))])
    isClosed_closedBall
  have hCF_diff : DifferentiableOn ℂ CF (closedBall c (3 / 4))ᶜ :=
    BOC.differentiableOn_cauchyTransform hF_int (disjoint_compl_right.mono_left hF_tsupp)
  have hdbar_η_tsupp : tsupport (BOC.dbar η) ⊆ (closedBall c (3 / 4))ᶜ :=
    (show tsupport (BOC.dbar η) ⊆ (ball c 1)ᶜ from closure_minimal (fun z hz hmem ↦
      (Function.mem_support.mp hz) (by rw [← dbar_eq_boc_dbar]; exact hdbar_η_zero_ball1 z hmem))
      isOpen_ball.isClosed_compl).trans
      (compl_subset_compl.mpr (closedBall_subset_ball (by norm_num)))
  have hg_cont : Continuous g := by
    have h1 := BOC.continuous_mul_of_tsupport_subset
      (isClosed_closedBall (x := c) (ε := (3 / 4 : ℝ))).isOpen_compl hCF_diff.continuousOn
      (BOC.continuous_dbar (BOC.contDiff_one_of_top hη_cd)) hdbar_η_tsupp
    rw [show g = fun z ↦ -(CF z * BOC.dbar η z) from by ext z; simp [g, dbar_eq_boc_dbar, mul_comm]]
    exact h1.neg
  have hg_supp : ∀ z ∉ closedBall c 2, g z = 0 := fun z hz ↦ by simp [g, hdbar_η_zero_out z hz]
  have hfk_int : Integrable fk :=
    ((integrableOn_compact_of_eLpNorm_mul_exp_lt_top hφ.continuous hp hf hfp
      (isCompact_closedBall c 1)).mono_set (hsq_sub_ball.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))))).integrable_indicator
      (measurableSet_unitSquare k)
  have hfg_loc : LocallyIntegrableOn (fk - g) univ :=
    (hfk_int.sub (hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c 2) fun z hz ↦ by
        by_contra h; exact hz (hg_supp z h)))).locallyIntegrable.locallyIntegrableOn _
  have hv_sol : IsWeakDbarSol univ v (fk - g) := by
    refine ⟨hv_loc, hfg_loc, fun α hα hαc _ ↦ ?_⟩
    let αt : ℂ → ℂ := fun z ↦ η z * α z
    have hweak := hCF_sol.2.2 αt (hη_cd.mul hα) hαc.mul_left (subset_univ _)
    have hα1 := BOC.contDiff_one_of_top hα
    have hi_g : Integrable fun z ↦ (dbar η z * CF z) * α z := by
      rw [show (fun z ↦ (dbar η z * CF z) * α z) = fun z ↦ (-g z) * α z from by ext z; simp [g]]
      exact (hg_cont.neg.mul hα1.continuous).integrable_of_hasCompactSupport hαc.mul_left
    have hi_v : Integrable fun z ↦ v z * dbar α z :=
      BOC.integrable_mul_dbar_of_locallyIntegrableOn hv_loc hα1 hαc (subset_univ _)
    have hi_fk : Integrable fun z ↦ fk z * α z := by
      obtain ⟨B_α, hB_α⟩ := hαc.isCompact.exists_bound_of_continuousOn hα1.continuous.continuousOn
      refine (hfk_int.norm.mul_const (max B_α 0)).mono'
        (hfk_int.aestronglyMeasurable.mul hα1.continuous.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hz : z ∈ tsupport α
      · exact (hB_α z hz).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
    have hd_αt : ∀ z, dbar αt z = dbar η z * α z + η z * dbar α z := fun z ↦ by
      rw [dbar_eq_boc_dbar, BOC.dbar_mul (hη_cd.differentiable (by simp) z)
        (hα.differentiable (by simp) z), ← dbar_eq_boc_dbar, ← dbar_eq_boc_dbar]
    have heq1 : (fun z ↦ CF z * dbar αt z) =
        fun z ↦ (dbar η z * CF z) * α z + v z * dbar α z := by
      ext z; rw [hd_αt z]; simp only [v]; ring
    have heq2 : (fun z ↦ F z * αt z) = fun z ↦ fk z * α z := by
      ext z; by_cases hz : z ∈ unitSquare k
      · have hχ1 : χ z = 1 := hχ_one z (ball_subset_closedBall (hsq_sub_ball.trans
          (ball_subset_ball (by norm_num)) hz))
        simp only [F, fk, αt, η, indicator_of_mem hz, hχ1, one_mul]
        rw [mul_assoc (f z), ← mul_assoc (Complex.exp (-h z)), ← Complex.exp_add,
          neg_add_cancel, Complex.exp_zero, one_mul]
      · simp [F, fk, hz]
    rw [heq1, heq2, integral_add hi_g hi_v] at hweak
    rw [show (fun z ↦ (fk - g) z * α z) = fun z ↦ fk z * α z + (dbar η z * CF z) * α z from by
      ext z; simp only [g, Pi.sub_apply]; ring, integral_add hi_fk hi_g]
    linear_combination hweak
  have hv_supp : ∀ z ∉ ball c 2, v z = 0 := fun z hz ↦ by
    rw [mem_ball, not_lt, dist_eq_norm] at hz
    simp [v, η, χ, stdBump.zero_of_le_dist (show stdBump.rOut ≤ dist (z - c) 0 by
      simpa [stdBump, dist_zero_right] using hz)]
  refine ⟨v, g, h, hv_meas, hg_cont, hg_supp, hh, hhb, hv_sol, hv_supp, ?_, ?_⟩
  · intro z
    by_cases hz1 : z ∈ ball c 1
    · rw [show g z = 0 by simp [g, hdbar_η_zero_ball1 z hz1], norm_zero, zero_mul]; positivity
    · by_cases hz2 : z ∈ closedBall c 2
      · have h1_le : 1 ≤ dist z c := by simpa [mem_ball] using hz1
        have hCF_le : ‖CF z‖ ≤ (4 / Real.pi) * Real.exp (K₀ + φ c) *
            (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
              (volume.restrict (unitSquare k))).toReal := by
          have hpt : ∀ ζ, ‖F ζ / (z - ζ)‖ₑ ≤ 4 * ‖F ζ‖ₑ := fun ζ ↦ by
            by_cases hζ : ζ ∈ unitSquare k
            · have hζc := dist_lt_three_quarters_of_mem_unitSquare hζ
              have htri := dist_triangle z ζ c
              have hdzζ : (1 / 4 : ℝ) ≤ ‖z - ζ‖ := by rw [← dist_eq_norm]; linarith
              rw [div_eq_mul_inv, eNorm_mul, mul_comm, ← ofReal_norm, norm_inv,
                show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
              exact mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (by norm_num) (by linarith))) zero_le
            · simp [F, hζ]
          have hnorm_int : ‖∫ ζ, F ζ / (z - ζ)‖ ≤ 4 * (∫⁻ ζ, ‖F ζ‖ₑ).toReal := by
            have h1 : ‖∫ ζ, F ζ / (z - ζ)‖ₑ ≤ ∫⁻ ζ, 4 * ‖F ζ‖ₑ :=
              (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)
            rw [lintegral_const_mul' _ _ (by norm_num), ← ofReal_norm] at h1
            have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hF_int.2.ne) h1
            rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
              show (4 : ℝ≥0∞).toReal = 4 by norm_num] at h2
          have hF_toReal : (∫⁻ ζ, ‖F ζ‖ₑ).toReal ≤ Real.exp (K₀ + φ c) *
              (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
                (volume.restrict (unitSquare k))).toReal := by
            have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_lt.ne)
              hF_L1_le
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
          dsimp only [CF]; rw [BOC.cauchyTransform, norm_mul, norm_div, norm_one,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          exact (mul_le_mul_of_nonneg_left (hnorm_int.trans (mul_le_mul_of_nonneg_left hF_toReal
            (by norm_num))) (by positivity)).trans_eq (by ring)
        have hdbar_χ : ‖dbar χ z‖ ≤ B_χ := by
          rw [dbar_eq_boc_dbar, BOC.dbar_comp_sub (fun w ↦ (stdBump w : ℂ)) c z, ← dbar_eq_boc_dbar]
          exact hB_χ (z - c)
        have hexp_z : ‖Complex.exp (h z)‖ * Real.exp (-φ z) ≤ Real.exp (K₀ - φ c) := by
          rw [Complex.norm_exp, ← Real.exp_add]
          exact Real.exp_le_exp.mpr
            (by linarith [(abs_le.mp (hhb z (closedBall_subset_ball (by norm_num) hz2))).1])
        have hexp_cancel : Real.exp (K₀ - φ c) * Real.exp (K₀ + φ c) = Real.exp (2 * K₀) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ‖g z‖ * Real.exp (-φ z)
            = ‖dbar χ z‖ * (‖Complex.exp (h z)‖ * Real.exp (-φ z)) * ‖CF z‖ := by
              simp only [g, norm_neg, hη_dbar z, norm_mul]; ring
          _ ≤ B_χ * Real.exp (K₀ - φ c) * ((4 / Real.pi) * Real.exp (K₀ + φ c) *
                (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
                  (volume.restrict (unitSquare k))).toReal) := by gcongr
          _ = _ := by rw [← hexp_cancel]; ring
      · rw [hg_supp z hz2, norm_zero, zero_mul]; positivity
  · intro z
    by_cases hz : z ∈ ball c 2
    · have hz5 : z ∈ ball c 5 := ball_subset_ball (by norm_num) hz
      have hCF_e : ‖CF z‖ₑ ≤ ENNReal.ofReal (1 / Real.pi) * ∫⁻ ζ, ‖F ζ / (z - ζ)‖ₑ := by
        dsimp only [CF]
        rw [BOC.cauchyTransform, eNorm_mul, ← ofReal_norm, norm_div, norm_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le
      have hexp_z : ‖Complex.exp (h z)‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
          ENNReal.ofReal (Real.exp (K₀ - φ c)) := by
        rw [← ofReal_norm, Complex.norm_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hhb z hz5)).1]))
      have hint_F : ∫⁻ ζ, ‖F ζ / (z - ζ)‖ₑ ≤ ENNReal.ofReal (Real.exp (K₀ + φ c)) *
          ∫⁻ ζ in unitSquare k, locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := by
        calc ∫⁻ ζ, ‖F ζ / (z - ζ)‖ₑ
            = ∫⁻ ζ in unitSquare k, ‖f ζ * Complex.exp (-h ζ) / (z - ζ)‖ₑ := by
              rw [← lintegral_indicator (measurableSet_unitSquare k)]
              exact lintegral_congr fun ζ ↦ by by_cases hζ : ζ ∈ unitSquare k <;> simp [F, hζ]
          _ ≤ ∫⁻ ζ in unitSquare k, ENNReal.ofReal (Real.exp (K₀ + φ c)) *
                (locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ) := by
              refine setLIntegral_mono_ae' (measurableSet_unitSquare k) (ae_of_all _ fun ζ hζ ↦ ?_)
              have hdzζ : z - ζ ∈ ball (0 : ℂ) 3 := by
                rw [mem_ball, dist_zero_right, ← dist_eq_norm]
                have h1 : dist z c < 2 := hz
                have h2 : dist ζ c < 3 / 4 := dist_lt_three_quarters_of_mem_unitSquare hζ
                linarith [dist_triangle_right z ζ c]
              have hbd := (abs_le.mp (hhb ζ (hsq_sub_ball5 hζ))).2
              have hexp : Real.exp (-(h ζ).re) ≤ Real.exp (K₀ + φ c) * Real.exp (-φ ζ) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
              have hreal : ‖f ζ * Complex.exp (-h ζ) / (z - ζ)‖ ≤
                  Real.exp (K₀ + φ c) * (‖z - ζ‖⁻¹ * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖) := by
                rw [norm_div, norm_mul, Complex.norm_exp, neg_re, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv]
                exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
                  (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by ring)
              simp only [locCauchyKernel, indicator_of_mem hdzζ, ← ofReal_norm]
              refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
                ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
          _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hc_eq : ENNReal.ofReal (Real.exp (K₀ - φ c)) *
          (ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (Real.exp (K₀ + φ c))) =
          ENNReal.ofReal (Real.exp (2 * K₀) / Real.pi) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1; rw [mul_left_comm, ← Real.exp_add]
        simp only [show (K₀ - φ c) + (K₀ + φ c) = 2 * K₀ by ring]; ring
      calc ‖v z‖ₑ * ENNReal.ofReal (Real.exp (-φ z))
          = ‖χ z‖ₑ * (‖Complex.exp (h z)‖ₑ * ENNReal.ofReal (Real.exp (-φ z))) * ‖CF z‖ₑ := by
            simp only [v, η, eNorm_mul]; ring
        _ ≤ 1 * ENNReal.ofReal (Real.exp (K₀ - φ c)) *
              (ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal (Real.exp (K₀ + φ c)) *
                ∫⁻ ζ in unitSquare k, locCauchyKernel (z - ζ) *
                  ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ)) := by
            gcongr
            · rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hχ_norm z
            · exact hCF_e.trans (mul_le_mul_of_nonneg_left hint_F zero_le)
        _ = _ := by rw [← hc_eq]; ring
    · simp [hv_supp z hz]

private lemma build_local_w {m M C_DB ε C_pt C₁ : ℝ}
    (hm : 0 < m) (hmM : m ≤ M)
    (hC_DB : 0 < C_DB) (hε : 0 < ε) (hC_pt : 0 < C_pt) (hC₁ : 0 < C₁)
    (hdb : ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ → (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (ζ₀ : ℂ) (g : ℂ → ℂ), AEStronglyMeasurable g volume →
        (∀ z ∉ ball ζ₀ 3, g z = 0) →
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
          (∀ f : ℂ → ℂ, MemFock φ 2 f →
            ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0) ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z ζ₀)) ≤
            ENNReal.ofReal C_DB * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)))
    (hpt : ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m' : ℝ), IsBoundedLapWeight φ μ m' M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 1) →
        ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
          ENNReal.ofReal C_pt *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (ball a 1)))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_lap : ∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M)
    {c : ℂ} {g h : ℂ → ℂ} (hg_cont : Continuous g) (hg_supp : ∀ z ∉ closedBall c 2, g z = 0)
    (hh : DifferentiableOn ℂ h (ball c 5))
    (hhb : ∀ z ∈ ball c 5, |φ z - φ c - (h z).re| ≤ 480 * M)
    {A_real : ℝ} (hA_nn : 0 ≤ A_real)
    (hg_bd : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ C₁ * A_real) :
    ∃ w : ℂ → ℂ, AEStronglyMeasurable w volume ∧ IsWeakDbarSol univ w g ∧
      ∀ z, ‖w z‖ * Real.exp (-φ z) ≤
        max (C_pt * Real.exp ε * Real.sqrt (C_DB * Real.pi * 9) * C₁)
          ((C_pt * (Real.sqrt (C_DB * Real.pi * 9) * C₁ +
            Real.sqrt Real.pi * (20 * C₁ * Real.exp (2 * (480 * M)))) +
            20 * C₁ * Real.exp (2 * (480 * M))) * Real.exp (4 * ε)) *
          Real.exp (-ε * dist z c) * A_real := by
  set K₀ := 480 * M
  set R_db := C_DB * Real.pi * 9 * (C₁ * A_real) ^ 2
  have hsqrt_R : Real.sqrt R_db = Real.sqrt (C_DB * Real.pi * 9) * C₁ * A_real := by
    simp only [R_db]; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hg_supp3 : ∀ z ∉ ball c 3, g z = 0 :=
    fun z hz ↦ hg_supp z fun hm' ↦ hz (closedBall_subset_ball (by norm_num) hm')
  have hg_L2 : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
      ENNReal.ofReal (Real.pi * 9 * (C₁ * A_real) ^ 2) := by
    calc ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))
        ≤ ∫⁻ z, (ball c 3).indicator (fun _ ↦ ENNReal.ofReal ((C₁ * A_real) ^ 2)) z :=
          lintegral_mono fun z ↦ by
            by_cases hz : z ∈ ball c 3
            · rw [indicator_of_mem hz]; refine ENNReal.ofReal_le_ofReal ?_
              rw [show ‖g z‖ ^ 2 * Real.exp (-2 * φ z) = (‖g z‖ * Real.exp (-φ z)) ^ 2 by
                rw [mul_pow, ← Real.exp_nat_mul]; ring_nf]
              exact pow_le_pow_left₀ (by positivity) (hg_bd z) 2
            · simp [hg_supp3 z hz]
      _ = ENNReal.ofReal ((C₁ * A_real) ^ 2) * volume (ball c 3) := by
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const, mul_comm]
      _ = _ := by
          rw [BOC.volume_ball_complex c (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  obtain ⟨w₀, hw₀_sol, _, hw₀_decay⟩ := hdb φ hφ hφ_lap c g hg_cont.aestronglyMeasurable
    hg_supp3 (hg_L2.trans_lt ENNReal.ofReal_lt_top)
  have hw₀_decay' :
      ∫⁻ z, ENNReal.ofReal (‖w₀ z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z c)) ≤
        ENNReal.ofReal R_db := by
    refine hw₀_decay.trans ((mul_le_mul_of_nonneg_left hg_L2 zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hC_DB.le]; congr 1; simp only [R_db]; ring
  have hw₀_meas : AEStronglyMeasurable w₀ volume := by
    have := hw₀_sol.1.aestronglyMeasurable; rwa [Measure.restrict_univ] at this
  have hexp_meas : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    Complex.continuous_ofReal.comp hφ.continuous.neg.rexp
  have hw₀_w_meas : AEStronglyMeasurable (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) volume :=
    hw₀_meas.mul hexp_meas.aestronglyMeasurable
  have hbw := isBoundedLapWeight_of_contDiff hφ hm hmM hφ_lap
  have hw₀_L2_ball : ∀ z : ℂ, eLpNorm (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) 2
      (volume.restrict (ball z 1)) ≤ ENNReal.ofReal (Real.sqrt R_db) := fun z ↦ by
    refine eLpNorm_two_le_of_sq_le (hw₀_w_meas.mono_measure Measure.restrict_le_self)
      (by positivity) ?_
    calc ∫⁻ w in ball z 1, ‖w₀ w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ w, ENNReal.ofReal (‖w₀ w‖ ^ 2 * Real.exp (-2 * φ w)) := by
          rw [setLIntegral_congr_fun measurableSet_ball fun w _ ↦ eNorm_mul_exp_sq w]
          exact setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ w, ENNReal.ofReal (‖w₀ w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) :=
          lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (by
            have : 0 ≤ 2 * ε * dist w c := mul_nonneg (by positivity) dist_nonneg
            gcongr; linarith)
      _ ≤ ENNReal.ofReal R_db := hw₀_decay'
  set Ω_far : Set ℂ := (closedBall c 3)ᶜ
  have hw₀_far : BOC.IsWeakDbarSol Ω_far w₀ 0 :=
    (((isWeakDbarSol_iff_boc _ _ _).mp hw₀_sol).mono (subset_univ Ω_far)).congr
      isClosed_closedBall.isOpen_compl
      fun z hz ↦ hg_supp3 z fun hm' ↦ hz (ball_subset_closedBall hm')
  obtain ⟨H_far, hH_far_diff, hH_far_ae⟩ :=
    hw₀_far.exists_holomorphic isClosed_closedBall.isOpen_compl
  have hH_far_bd : ∀ z : ℂ, 4 ≤ dist z c → ‖H_far z‖ * Real.exp (-φ z) ≤
      C_pt * Real.exp ε * Real.sqrt (C_DB * Real.pi * 9) * C₁ *
        Real.exp (-ε * dist z c) * A_real := fun z hz ↦ by
    have hsub : ball z 1 ⊆ Ω_far := fun w hw ↦ by
      rw [mem_compl_iff, mem_closedBall, not_le]
      have htri := dist_triangle z w c
      rw [dist_comm z w] at htri; linarith [mem_ball.mp hw]
    have hpt_z := hpt φ _ m hbw 2 one_le_two (by norm_num) z H_far (hH_far_diff.mono hsub)
    have hae_z : (fun w ↦ H_far w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume.restrict (ball z 1)]
        fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ) :=
      (ae_restrict_of_ae_restrict_of_subset hsub hH_far_ae).mono fun _ hw ↦ by simp only [hw]
    rw [eLpNorm_congr_ae hae_z] at hpt_z
    have hL2_z : eLpNorm (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) 2 (volume.restrict (ball z 1)) ≤
        ENNReal.ofReal (Real.sqrt (Real.exp (2 * ε - 2 * ε * dist z c) * R_db)) := by
      refine eLpNorm_two_le_of_sq_le (hw₀_w_meas.mono_measure Measure.restrict_le_self)
        (by positivity) ?_
      calc ∫⁻ w in ball z 1, ‖w₀ w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ)
          = ∫⁻ w in ball z 1, ENNReal.ofReal (‖w₀ w‖ ^ 2 * Real.exp (-2 * φ w)) :=
            setLIntegral_congr_fun measurableSet_ball fun w _ ↦ eNorm_mul_exp_sq w
        _ ≤ ∫⁻ w in ball z 1, ENNReal.ofReal (Real.exp (2 * ε - 2 * ε * dist z c)) *
              ENNReal.ofReal (‖w₀ w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) := by
            refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun w hw ↦ ?_)
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; refine ENNReal.ofReal_le_ofReal ?_
            have htri := dist_triangle z w c; have hdw : dist w z < 1 := hw
            rw [dist_comm z w] at htri
            have hexp : Real.exp (-2 * φ w) ≤ Real.exp (2 * ε - 2 * ε * dist z c) *
                Real.exp (-2 * φ w + 2 * ε * dist w c) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
            exact (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)).trans_eq (by ring)
        _ = ENNReal.ofReal (Real.exp (2 * ε - 2 * ε * dist z c)) * ∫⁻ w in ball z 1,
              ENNReal.ofReal (‖w₀ w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w c)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left ((setLIntegral_le_lintegral _ _).trans hw₀_decay')
              zero_le
    have hpt_z' := hpt_z.trans (mul_le_mul_of_nonneg_left hL2_z zero_le)
    rw [← ENNReal.ofReal_mul hC_pt.le, ENNReal.ofReal_le_ofReal_iff (by positivity),
      Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, hsqrt_R,
      show (2 * ε - 2 * ε * dist z c) / 2 = ε - ε * dist z c by ring,
      Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hpt_z'
    exact hpt_z'.trans_eq (by ring)
  let G_near : ℂ → ℂ := fun ζ ↦ Complex.exp (-h ζ) * g ζ
  have hg_tsupp : tsupport g ⊆ closedBall c 2 :=
    closure_minimal (fun ζ hζ ↦ by by_contra hm'; exact hζ (hg_supp ζ hm')) isClosed_closedBall
  have hG_near_tsupp : tsupport G_near ⊆ closedBall c 2 := tsupport_mul_subset_right.trans hg_tsupp
  have hG_near_cont : Continuous G_near := BOC.continuous_mul_of_tsupport_subset isOpen_ball
    hh.neg.cexp.continuousOn hg_cont (hg_tsupp.trans (closedBall_subset_ball (by norm_num)))
  have hG_near_cs : HasCompactSupport G_near := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall c 2) fun ζ hζ ↦ by
      by_contra hm'; exact hζ (image_eq_zero_of_notMem_tsupport fun h ↦ hm' (hG_near_tsupp h))
  have hG_near_bd : ∀ ζ, ‖G_near ζ‖ ≤ C₁ * Real.exp (K₀ + φ c) * A_real := fun ζ ↦ by
    by_cases hζ : ζ ∈ closedBall c 2
    · have hexp : Real.exp (-(h ζ).re) ≤ Real.exp (K₀ + φ c - φ ζ) :=
        Real.exp_le_exp.mpr
          (by linarith [(abs_le.mp (hhb ζ (closedBall_subset_ball (by norm_num) hζ))).2])
      dsimp only [G_near]; rw [norm_mul, Complex.norm_exp, neg_re]
      calc Real.exp (-(h ζ).re) * ‖g ζ‖
          ≤ Real.exp (K₀ + φ c) * (‖g ζ‖ * Real.exp (-φ ζ)) :=
            (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq
              (by rw [sub_eq_add_neg, Real.exp_add]; ring)
        _ ≤ C₁ * Real.exp (K₀ + φ c) * A_real :=
            (mul_le_mul_of_nonneg_left (hg_bd ζ) (Real.exp_pos _).le).trans_eq (by ring)
    · simp only [G_near, hg_supp ζ hζ, mul_zero, norm_zero]; positivity
  let w_tilde : ℂ → ℂ := fun z ↦ Complex.exp (h z) * BOC.cauchyTransform G_near z
  have hw_tilde_bd : ∀ z ∈ ball c 5,
      ‖w_tilde z‖ * Real.exp (-φ z) ≤ 20 * C₁ * Real.exp (2 * K₀) * A_real := fun z hz ↦ by
    have hCF := BOC.norm_cauchyTransform_le hG_near_bd
      (hG_near_tsupp.trans (closedBall_subset_closedBall (by norm_num))) (ball_subset_closedBall hz)
    have hexp_z : Real.exp ((h z).re - φ z) ≤ Real.exp (K₀ - φ c) :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hhb z hz)).1])
    have hexp_c : Real.exp (K₀ - φ c) * Real.exp (K₀ + φ c) = Real.exp (2 * K₀) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [norm_mul, Complex.norm_exp, mul_assoc, mul_comm (‖BOC.cauchyTransform G_near z‖),
      ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
    exact (mul_le_mul hexp_z hCF (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [← hexp_c]; ring)
  have hw_tilde_sol : BOC.IsWeakDbarSol (ball c 5) w_tilde g := by
    have hw_cont : ContinuousOn w_tilde (ball c 5) :=
      hh.cexp.continuousOn.mul (BOC.continuous_cauchyTransform hG_near_cont hG_near_cs).continuousOn
    refine ⟨hw_cont.locallyIntegrableOn measurableSet_ball,
      hg_cont.continuousOn.locallyIntegrableOn measurableSet_ball, fun α hα hαc hs ↦ ?_⟩
    let αt : ℂ → ℂ := fun z ↦ Complex.exp (h z) * α z
    have hαt_cd : ContDiff ℝ (⊤ : ℕ∞) αt :=
      contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball
        (((hh.cexp.contDiffOn isOpen_ball).restrict_scalars ℝ).mul hα.contDiffOn)
        (tsupport_mul_subset_right.trans hs)
    have hweak := (BOC.isWeakDbarSol_cauchyTransform hG_near_cont hG_near_cs).2.2
      αt hαt_cd hαc.mul_left (subset_univ _)
    have hd_αt : ∀ z, BOC.dbar αt z = Complex.exp (h z) * BOC.dbar α z := fun z ↦ by
      by_cases hz : z ∈ ball c 5
      · have he_d : DifferentiableAt ℂ (fun w ↦ Complex.exp (h w)) z :=
          hh.cexp.differentiableAt (isOpen_ball.mem_nhds hz)
        rw [BOC.dbar_mul (he_d.restrictScalars ℝ) (hα.differentiable (by simp) z),
          BOC.dbar_eq_zero_of_differentiableAt he_d, zero_mul, zero_add]
      · rw [BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp fun hm' ↦
          hz (hs (tsupport_mul_subset_right hm'))),
          BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp fun hm' ↦ hz (hs hm'))]
        simp [BOC.dbar]
    have heq1 : (fun z ↦ BOC.cauchyTransform G_near z * BOC.dbar αt z) =
        fun z ↦ w_tilde z * BOC.dbar α z := by ext z; rw [hd_αt z]; simp only [w_tilde]; ring
    have heq2 : (fun z ↦ G_near z * αt z) = fun z ↦ g z * α z := by
      ext z
      calc Complex.exp (-h z) * g z * (Complex.exp (h z) * α z)
          = (Complex.exp (-h z) * Complex.exp (h z)) * (g z * α z) := by ring
        _ = g z * α z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rwa [heq1, heq2] at hweak
  have hdiff_sol : BOC.IsWeakDbarSol (ball c 5) (w₀ - w_tilde) 0 := by
    simpa only [sub_self] using
      BOC.IsWeakDbarSol.sub (((isWeakDbarSol_iff_boc _ _ _).mp hw₀_sol).mono (subset_univ _))
        hw_tilde_sol
  obtain ⟨H_near, hH_near_diff, hH_near_ae⟩ := hdiff_sol.exists_holomorphic isOpen_ball
  have hnear_bd : ∀ z ∈ ball c 4, ‖w_tilde z + H_near z‖ * Real.exp (-φ z) ≤
      (C_pt * (Real.sqrt (C_DB * Real.pi * 9) * C₁ +
        Real.sqrt Real.pi * (20 * C₁ * Real.exp (2 * K₀))) +
        20 * C₁ * Real.exp (2 * K₀)) * A_real := fun z hz ↦ by
    have hz5 : z ∈ ball c 5 := ball_subset_ball (by norm_num) hz
    have hsub : ball z 1 ⊆ ball c 5 := fun w hw ↦ by
      rw [mem_ball] at hz hw ⊢; linarith [dist_triangle w z c]
    have hpt_z := hpt φ _ m hbw 2 one_le_two (by norm_num) z H_near (hH_near_diff.mono hsub)
    have hae_z : (fun w ↦ H_near w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume.restrict (ball z 1)]
        (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) -
          (fun w ↦ w_tilde w * (Real.exp (-φ w) : ℂ)) :=
      (ae_restrict_of_ae_restrict_of_subset hsub hH_near_ae).mono fun w hw ↦ by
        dsimp only [Pi.sub_apply] at hw ⊢; rw [← hw, sub_mul]
    rw [eLpNorm_congr_ae hae_z] at hpt_z
    have hm_wt : AEStronglyMeasurable (fun w ↦ w_tilde w * (Real.exp (-φ w) : ℂ))
        (volume.restrict (ball z 1)) :=
      ((hh.cexp.continuousOn.mul
        (BOC.continuous_cauchyTransform hG_near_cont hG_near_cs).continuousOn).mono hsub |>.mul
        hexp_meas.continuousOn).aestronglyMeasurable measurableSet_ball
    have hw_tilde_L2 : eLpNorm (fun w ↦ w_tilde w * (Real.exp (-φ w) : ℂ)) 2
        (volume.restrict (ball z 1)) ≤
        ENNReal.ofReal (Real.sqrt (Real.pi * (20 * C₁ * Real.exp (2 * K₀) * A_real) ^ 2)) := by
      refine eLpNorm_two_le_of_sq_le hm_wt (by positivity) ?_
      calc ∫⁻ w in ball z 1, ‖w_tilde w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ _w in ball z 1, ENNReal.ofReal ((20 * C₁ * Real.exp (2 * K₀) * A_real) ^ 2) := by
            refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun w hw ↦ ?_)
            rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              ← ENNReal.ofReal_pow (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact hw_tilde_bd w (hsub hw)
        _ = ENNReal.ofReal ((20 * C₁ * Real.exp (2 * K₀) * A_real) ^ 2) * volume (ball z 1) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal (Real.pi * (20 * C₁ * Real.exp (2 * K₀) * A_real) ^ 2) := by
            rw [BOC.volume_ball_complex z zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have htri : eLpNorm ((fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) -
        (fun w ↦ w_tilde w * (Real.exp (-φ w) : ℂ))) 2 (volume.restrict (ball z 1)) ≤
        ENNReal.ofReal (Real.sqrt R_db +
          Real.sqrt (Real.pi * (20 * C₁ * Real.exp (2 * K₀) * A_real) ^ 2)) := by
      rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hw₀_L2_ball z) hw_tilde_L2)
    have hH_le := hpt_z.trans (mul_le_mul_of_nonneg_left htri zero_le)
    rw [← ENNReal.ofReal_mul hC_pt.le, ENNReal.ofReal_le_ofReal_iff (by positivity), hsqrt_R,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)] at hH_le
    calc ‖w_tilde z + H_near z‖ * Real.exp (-φ z)
        ≤ ‖H_near z‖ * Real.exp (-φ z) + ‖w_tilde z‖ * Real.exp (-φ z) :=
          (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le).trans_eq (by ring)
      _ ≤ _ := by linarith [hH_le, hw_tilde_bd z hz5]
  let w : ℂ → ℂ := fun z ↦ if dist z c < 4 then w_tilde z + H_near z else H_far z
  have hw_ae : w =ᵐ[volume] w₀ := by
    have h1 : ∀ᵐ z ∂(volume.restrict (ball c 4)), w z = w₀ z := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num : (4 : ℝ) ≤ 5))
          hH_near_ae] with z hz hHn
      simp only [w, mem_ball.mp hz, ↓reduceIte, ← hHn, Pi.sub_apply]; ring
    have h2 : ∀ᵐ z ∂(volume.restrict (ball c 4)ᶜ), w z = w₀ z := by
      have hsub : (ball c 4)ᶜ ⊆ Ω_far := fun z hz ↦ by
        rw [mem_compl_iff, mem_ball, not_lt] at hz
        rw [mem_compl_iff, mem_closedBall, not_le]; linarith
      filter_upwards [ae_restrict_mem measurableSet_ball.compl,
        ae_restrict_of_ae_restrict_of_subset hsub hH_far_ae] with z hz hHf
      simp only [w, show ¬ dist z c < 4 from by simpa [mem_ball] using hz, ↓reduceIte, hHf]
    rw [Filter.EventuallyEq, ae_iff,
      (Set.inter_union_compl {z | w z ≠ w₀ z} (ball c 4)).symm, measure_union_null]
    · rwa [← Measure.restrict_apply' measurableSet_ball, ← ae_iff]
    · rwa [← Measure.restrict_apply' measurableSet_ball.compl, ← ae_iff]
  refine ⟨w, hw₀_meas.congr hw_ae.symm, isWeakDbarSol_congr_ae hw₀_sol hw_ae, fun z ↦ ?_⟩
  by_cases hz : dist z c < 4
  · simp only [w, hz, ↓reduceIte]
    let C_near := C_pt * (Real.sqrt (C_DB * Real.pi * 9) * C₁ +
      Real.sqrt Real.pi * (20 * C₁ * Real.exp (2 * K₀))) + 20 * C₁ * Real.exp (2 * K₀)
    have hexp1 : (1 : ℝ) ≤ Real.exp (4 * ε) * Real.exp (-ε * dist z c) := by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hnn : 0 ≤ C_near := by positivity
    calc ‖w_tilde z + H_near z‖ * Real.exp (-φ z)
        ≤ C_near * A_real := hnear_bd z hz
      _ = C_near * 1 * A_real := by rw [mul_one]
      _ ≤ C_near * (Real.exp (4 * ε) * Real.exp (-ε * dist z c)) * A_real :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hnn) hA_nn
      _ = C_near * Real.exp (4 * ε) * Real.exp (-ε * dist z c) * A_real := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.exp_pos _).le) hA_nn
  · simp only [w, hz, ↓reduceIte]
    exact (hH_far_bd z (not_lt.mp hz)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hA_nn).trans_eq (by ring))

/-! ### Smooth Theorem A and main Theorem A -/

private lemma theoremA_smooth (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C₀ : ℝ≥0, ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
          eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
            C₀ * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  have hM : 0 < M := hm.trans_le hmM
  obtain ⟨B_χ, hB_χ0, hB_χ⟩ := stdBump_dbar_bound
  obtain ⟨C_DB, ε, hC_DB, hε, hdb⟩ := delin_berndtsson_decay_aux m M 3 hm hmM (by norm_num)
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_local_pointwise_bound M 1 hM one_pos le_rfl
  set K₀ := 480 * M
  set C₁ := 4 / Real.pi * B_χ * Real.exp (2 * K₀)
  have hC₁ : 0 < C₁ := by positivity
  set C₂ := max (C_pt * Real.exp ε * Real.sqrt (C_DB * Real.pi * 9) * C₁)
    ((C_pt * (Real.sqrt (C_DB * Real.pi * 9) * C₁ +
      Real.sqrt Real.pi * (20 * C₁ * Real.exp (2 * K₀))) +
      20 * C₁ * Real.exp (2 * K₀)) * Real.exp (4 * ε))
  set S_ε := Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2)
  set C_v := 6 * Real.exp (2 * K₀)
  set C_w := C₂ * S_ε
  set C₀ : ℝ≥0 := Real.toNNReal (C_v + C_w)
  have hC₀_coe : (C₀ : ℝ≥0∞) = ENNReal.ofReal C_v + ENNReal.ofReal C_w := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ⟨C₀, fun φ hφ hφ_lap p hp f hf hfp ↦ ?_⟩
  have hbounds : ∀ z, |paperLap φ z| ≤ M := fun z ↦
    abs_le.mpr ⟨by linarith [(hφ_lap z).1, hm, hM], (hφ_lap z).2⟩
  choose vs gs hs hvs_meas hgs_cont hgs_supp hhs_diff hhs_bd hvs_sol hvs_supp hgs_bd hvs_bd
    using fun k : ℤ × ℤ ↦ build_local_v hφ hbounds hp hf hfp hB_χ0 hB_χ k
  let As : ℤ × ℤ → ℝ≥0∞ := fun k ↦
    eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k))
  have hAs_lt : ∀ k, As k < ∞ :=
    fun k ↦ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hfp
  choose ws hws_meas hws_sol hws_bd using fun k : ℤ × ℤ ↦
    build_local_w hm hmM hC_DB hε hC_pt hC₁ hdb hpt hφ hφ_lap (hgs_cont k) (hgs_supp k)
      (hhs_diff k) (hhs_bd k) ENNReal.toReal_nonneg (hgs_bd k)
  let v_sum : ℂ → ℂ := fun z ↦ ∑' k : ℤ × ℤ, vs k z
  let w_sum : ℂ → ℂ := fun z ↦ ∑' k : ℤ × ℤ, ws k z
  let u : ℂ → ℂ := fun z ↦ v_sum z + w_sum z
  have hv_summ : ∀ z : ℂ, Summable fun k : ℤ × ℤ ↦ vs k z := fun z ↦ by
    let F_fin : Finset (ℤ × ℤ) :=
      (Finset.Icc ⌊z.re - 3⌋ ⌈z.re + 3⌉).product (Finset.Icc ⌊z.im - 3⌋ ⌈z.im + 3⌉)
    refine summable_of_ne_finset_zero (s := F_fin) fun k hk ↦ ?_
    by_contra hnz; apply hk
    have hz : z ∈ ball (sqCenter k) 2 := by by_contra hb; exact hnz (hvs_supp k z hb)
    rw [mem_ball, dist_eq_norm] at hz
    have hre := (Complex.abs_re_le_norm (z - sqCenter k)).trans_lt hz
    have him := (Complex.abs_im_le_norm (z - sqCenter k)).trans_lt hz
    simp only [sqCenter, Complex.sub_re, Complex.sub_im, abs_lt] at hre him
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith),
      Int.le_ceil_iff.mpr (by linarith)⟩, Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith),
      Int.le_ceil_iff.mpr (by linarith)⟩⟩
  have hw_summ : ∀ z : ℂ, Summable fun k : ℤ × ℤ ↦ ws k z := fun z ↦ by
    have hne : (∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k)))) ≠ ∞ :=
      ((tsum_exp_neg_mul_dist_le hε z).trans_lt ENNReal.ofReal_lt_top).ne
    have hE_summ : Summable fun k : ℤ × ℤ ↦ Real.exp (-ε * dist z (sqCenter k)) := by
      simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using ENNReal.summable_toReal hne
    have hB : ∀ k, (As k).toReal ≤
        (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume).toReal :=
      fun k ↦ ENNReal.toReal_mono hfp.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hE_summ.mul_left (Real.exp (φ z) * C₂ *
        (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume).toReal))
    calc ‖ws k z‖ = Real.exp (φ z) * (‖ws k z‖ * Real.exp (-φ z)) := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (φ z) * (C₂ * Real.exp (-ε * dist z (sqCenter k)) * (As k).toReal) :=
          mul_le_mul_of_nonneg_left (hws_bd k z) (Real.exp_pos _).le
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB k) (by positivity))
          (Real.exp_pos _).le).trans_eq (by ring)
  let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  have hsum_meas : ∀ {E : Type} [NormedAddCommGroup E] [CompleteSpace E] (fs : ℤ × ℤ → ℂ → E),
      (∀ k, AEStronglyMeasurable (fs k) volume) → (∀ z, Summable fun k ↦ fs k z) →
      AEStronglyMeasurable (fun z ↦ ∑' k, fs k z) volume := fun fs hm hs ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hm (e i))
      (ae_of_all _ fun z ↦ by
        rw [show (∑' k, fs k z) = ∑' i, fs (e i) z from (e.tsum_eq _).symm]
        exact ((hs z).comp_injective e.injective).hasSum.tendsto_sum_nat)
  have hv_sum_meas : AEStronglyMeasurable v_sum volume := hsum_meas vs hvs_meas hv_summ
  have hw_sum_meas : AEStronglyMeasurable w_sum volume := hsum_meas ws hws_meas hw_summ
  have hexp_meas : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    Complex.continuous_ofReal.comp hφ.continuous.neg.rexp
  let v_norm : ℂ → ℂ := fun z ↦ ((∑' k : ℤ × ℤ, ‖vs k z‖ : ℝ) : ℂ)
  have hv_norm_meas : AEStronglyMeasurable v_norm volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hsum_meas (fun k z ↦ ‖vs k z‖) (fun k ↦ (hvs_meas k).norm) fun z ↦ (hv_summ z).norm)
  have hv_norm_e : ∀ z, (∑' k : ℤ × ℤ, ‖vs k z‖ₑ) = ‖v_norm z‖ₑ := fun z ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hv_summ z).norm]
    exact tsum_congr fun k ↦ (ofReal_norm _).symm
  have hv_norm_pt : ∀ z, ‖v_norm z * (Real.exp (-φ z) : ℂ)‖ₑ ≤
      ENNReal.ofReal (Real.exp (2 * K₀) / Real.pi) *
        ∫⁻ ζ : ℂ, locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := fun z ↦ by
    have heq : ‖v_norm z * (Real.exp (-φ z) : ℂ)‖ₑ =
        (∑' k : ℤ × ℤ, ‖vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) := by
      rw [eNorm_mul, hv_norm_e z, ← ofReal_norm (Real.exp (-φ z) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hiUnion : (∑' k : ℤ × ℤ, ∫⁻ ζ in unitSquare k,
          locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ) =
        ∫⁻ ζ : ℂ, locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := by
      rw [← lintegral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare,
        iUnion_unitSquare, Measure.restrict_univ]
    rw [heq, ← ENNReal.tsum_mul_right]
    exact (tsum_le_tsum fun k ↦ hvs_bd k z).trans_eq (by rw [ENNReal.tsum_mul_left, hiUnion])
  have hv_norm_lp : eLpNorm (fun z ↦ v_norm z * (Real.exp (-φ z) : ℂ)) p volume ≤
      ENNReal.ofReal C_v * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
    have hC_eq : ENNReal.ofReal (Real.exp (2 * K₀) / Real.pi) * ∫⁻ u : ℂ, locCauchyKernel u =
        ENNReal.ofReal C_v := by
      rw [lintegral_locCauchyKernel, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [C_v]; field_simp [Real.pi_ne_zero]
    rw [← hC_eq]
    exact young_eLpNorm_conv_le measurable_locCauchyKernel
      (hv_norm_meas.mul hexp_meas.aestronglyMeasurable) (hf.mul hexp_meas.aestronglyMeasurable)
      hp ENNReal.ofReal_ne_top hv_norm_pt
  have hv_lp : eLpNorm (fun z ↦ v_sum z * (Real.exp (-φ z) : ℂ)) p volume ≤
      ENNReal.ofReal C_v * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
    refine (eLpNorm_mono_eNorm (hv_sum_meas.mul hexp_meas.aestronglyMeasurable) fun z ↦ ?_).trans
      hv_norm_lp
    rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [Pi.mul_apply]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr; simpa only [v_sum] using norm_tsum_le_tsum_norm (hv_summ z).norm
  have hw_pt_term : ∀ z k, ‖ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
      ENNReal.ofReal C₂ * (ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k) :=
    fun z k ↦ by
      have he := ENNReal.ofReal_le_ofReal ((hws_bd k z).trans_eq (by ring :
        C₂ * Real.exp (-ε * dist z (sqCenter k)) * (As k).toReal =
          C₂ * (Real.exp (-ε * dist z (sqCenter k)) * (As k).toReal)))
      rwa [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_toReal (hAs_lt k).ne] at he
  have hw_pt_sum : ∀ z : ℂ, ‖w_sum z * (Real.exp (-φ z) : ℂ)‖ₑ ≤ ENNReal.ofReal C₂ *
      ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k := fun z ↦ by
    have hnorm_sum : ‖w_sum z‖ₑ ≤ ∑' k : ℤ × ℤ, ‖ws k z‖ₑ := by
      rw [← ofReal_norm, ← tsum_congr fun k ↦ ofReal_norm (ws k z),
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hw_summ z).norm]
      exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hw_summ z).norm)
    calc ‖w_sum z * (Real.exp (-φ z) : ℂ)‖ₑ
        = ‖w_sum z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) := by
          rw [eNorm_mul, ← ofReal_norm (Real.exp (-φ z) : ℂ), Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ (∑' k : ℤ × ℤ, ‖ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) := by gcongr
      _ = ∑' k : ℤ × ℤ, ‖ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) :=
          ENNReal.tsum_mul_right.symm
      _ ≤ ∑' k : ℤ × ℤ, ENNReal.ofReal C₂ *
            (ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k) :=
          tsum_le_tsum (hw_pt_term z)
      _ = _ := ENNReal.tsum_mul_left
  have hw_tsum_top : ∀ z : ℂ, ENNReal.ofReal C₂ *
        ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k ≤
      ENNReal.ofReal C_w * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume := fun z ↦
    calc ENNReal.ofReal C₂ *
            ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k
        ≤ ENNReal.ofReal C₂ * ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume := by
          gcongr; exact eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal S_ε *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume) := by
          rw [ENNReal.tsum_mul_right]; gcongr; exact tsum_exp_neg_mul_dist_le hε z
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hw_lp : eLpNorm (fun z ↦ w_sum z * (Real.exp (-φ z) : ℂ)) p volume ≤
      ENNReal.ofReal C_w * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
    have hw_meas_w : AEStronglyMeasurable (fun z ↦ w_sum z * (Real.exp (-φ z) : ℂ)) volume :=
      hw_sum_meas.mul hexp_meas.aestronglyMeasurable
    have hf_meas_w : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) volume :=
      hf.mul hexp_meas.aestronglyMeasurable
    by_cases hp_inf : p = ∞
    · have htop : ∀ z, ‖w_sum z * (Real.exp (-φ z) : ℂ)‖ₑ ≤
          ENNReal.ofReal C_w * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) ∞ volume := fun z ↦
        (hw_pt_sum z).trans (by simpa only [hp_inf] using hw_tsum_top z)
      subst hp_inf
      rw [eLpNorm_exponent_top hw_meas_w, eLpNorm_exponent_top hf_meas_w,
        eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
      exact essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ (htop z).trans_eq (by
        rw [eLpNorm_exponent_top hf_meas_w, eLpNormEssSup_eq_essSup_eNorm]))
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hq : 1 ≤ p.toReal := ENNReal.toReal_mono hp_inf hp
      have hq0 : 0 < p.toReal := by linarith
      set q := p.toReal
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hw_meas_w,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hf_meas_w]
      have hAs_pow : (∑' k : ℤ × ℤ, As k ^ q) = ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q := by
        rw [tsum_congr fun k ↦ show As k ^ q =
              ∫⁻ ζ in unitSquare k, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q from by
            dsimp only [As]
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf
              (hf_meas_w.mono_measure Measure.restrict_le_self), one_div, ← ENNReal.rpow_mul,
              inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one],
          ← lintegral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare,
          iUnion_unitSquare, Measure.restrict_univ]
      have hS_le : ENNReal.ofReal (2 * Real.pi / ε ^ 2) ≤ ENNReal.ofReal S_ε :=
        ENNReal.ofReal_le_ofReal ((one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (by positivity)))
      have hsum_pow : ∀ z : ℂ,
          (∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k) ^ q ≤
          ENNReal.ofReal S_ε ^ (q - 1) *
            ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k ^ q :=
        fun z ↦ (tsum_mul_rpow_le_of_one_le _ As hq).trans (mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow (tsum_exp_neg_mul_dist_le hε z) (sub_nonneg.mpr hq)) zero_le)
      have hpow : ∫⁻ z, ‖w_sum z * (Real.exp (-φ z) : ℂ)‖ₑ ^ q ≤
          ENNReal.ofReal C_w ^ q * ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q :=
        calc ∫⁻ z, ‖w_sum z * (Real.exp (-φ z) : ℂ)‖ₑ ^ q
            ≤ ∫⁻ z, (ENNReal.ofReal C₂ * ∑' k : ℤ × ℤ,
                ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k) ^ q :=
              lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (hw_pt_sum z) hq0.le
          _ = ENNReal.ofReal C₂ ^ q * ∫⁻ z, (∑' k : ℤ × ℤ,
                ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k) ^ q := by
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
              exact lintegral_const_mul' _ _
                (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne
          _ ≤ ENNReal.ofReal C₂ ^ q * ∫⁻ z, ENNReal.ofReal S_ε ^ (q - 1) *
                ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k ^ q :=
              mul_le_mul_of_nonneg_left (lintegral_mono hsum_pow) zero_le
          _ = ENNReal.ofReal C₂ ^ q * (ENNReal.ofReal S_ε ^ (q - 1) * ∫⁻ z,
                ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * As k ^ q) := by
              rw [lintegral_const_mul' _ _
                (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hq) ENNReal.ofReal_ne_top).ne]
          _ = ENNReal.ofReal C₂ ^ q * (ENNReal.ofReal S_ε ^ (q - 1) *
                (ENNReal.ofReal (2 * Real.pi / ε ^ 2) * ∑' k : ℤ × ℤ, As k ^ q)) := by
              have hm_exp : ∀ k : ℤ × ℤ, Measurable fun z : ℂ ↦
                  ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) := fun k ↦
                ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
                  (measurable_const.mul (continuous_id.dist continuous_const).measurable))
              congr 2; rw [lintegral_tsum fun k ↦ ((hm_exp k).mul_const (As k ^ q)).aemeasurable]
              rw [tsum_congr fun k ↦ (lintegral_mul_const _ (hm_exp k)).trans (by
                rw [show (∫⁻ z, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k)))) =
                    ENNReal.ofReal (2 * Real.pi / ε ^ 2) by
                  simpa only [dist_comm] using lintegral_exp_neg_mul_dist (sqCenter k) hε]),
                ENNReal.tsum_mul_left]
          _ ≤ ENNReal.ofReal C₂ ^ q * (ENNReal.ofReal S_ε ^ (q - 1) *
                (ENNReal.ofReal S_ε * ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q)) := by
              rw [hAs_pow]; gcongr
          _ = ENNReal.ofReal C_w ^ q * ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q := by
              rw [← mul_assoc (ENNReal.ofReal S_ε ^ (q - 1))]
              nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal S_ε)]
              rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one, sub_add_cancel,
                ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
                ← ENNReal.ofReal_mul (by positivity)]
      have hr := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hq0.le)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hr
  have hu_lp : eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
      C₀ * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
    rw [show (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) =
        (fun z ↦ v_sum z * (Real.exp (-φ z) : ℂ)) +
          (fun z ↦ w_sum z * (Real.exp (-φ z) : ℂ)) from by ext z; simp [u, add_mul]]
    exact (eLpNorm_add_le hp).trans ((add_le_add hv_lp hw_lp).trans_eq (by rw [← add_mul, hC₀_coe]))
  have hu_meas : AEStronglyMeasurable u volume := hv_sum_meas.add hw_sum_meas
  have hu_lp_lt : eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume < ∞ :=
    hu_lp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfp)
  refine ⟨u, ⟨locallyIntegrable_of_eLpNorm_mul_exp_lt_top hφ.continuous hp hu_meas hu_lp_lt,
    locallyIntegrable_of_eLpNorm_mul_exp_lt_top hφ.continuous hp hf hfp,
    fun α hα hαc _ ↦ ?_⟩, hu_lp⟩
  let uk : ℤ × ℤ → ℂ → ℂ := fun k z ↦ vs k z + ws k z
  let fk : ℤ × ℤ → ℂ → ℂ := fun k ↦ (unitSquare k).indicator f
  have huk_sol : ∀ k : ℤ × ℤ, IsWeakDbarSol univ (uk k) (fk k) := fun k ↦ by
    have hsum := isWeakDbarSol_add (hvs_sol k) (hws_sol k)
    rwa [show (unitSquare k).indicator f - gs k + gs k = fk k from sub_add_cancel _ _] at hsum
  have hα1 := BOC.contDiff_one_of_top hα
  have hu_eq : ∀ z, u z * dbar α z = ∑' k : ℤ × ℤ, uk k z * dbar α z := fun z ↦ by
    rw [← show ∑' k : ℤ × ℤ, uk k z = u z from
      by simpa only [uk, u, v_sum, w_sum] using (hv_summ z).tsum_add (hw_summ z), ← tsum_mul_right]
  have hf_eq : ∀ z, f z * α z = ∑' k : ℤ × ℤ, fk k z * α z := fun z ↦ by
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (iUnion_unitSquare ▸ mem_univ z)
    rw [tsum_eq_single k₀ fun k hk ↦ by
      simp [fk, Set.disjoint_right.mp (pairwise_disjoint_unitSquare hk) hk₀]]
    simp [fk, hk₀]
  obtain ⟨B_dα, hB_dα⟩ := hαc.isCompact.exists_bound_of_continuousOn
    (BOC.continuous_dbar hα1).continuousOn
  obtain ⟨B_φ, hB_φ⟩ := hαc.isCompact.exists_bound_of_continuousOn hφ.continuous.rexp.continuousOn
  have hB_dα' : ∀ z, ‖dbar α z‖ ≤ max B_dα 0 := fun z ↦ by
    rw [dbar_eq_boc_dbar]
    by_cases hz : z ∈ tsupport α
    · exact (hB_dα z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (BOC.tsupport_dbar_subset α h), norm_zero]
      exact le_max_right _ _
  have huk_meas : ∀ k : ℤ × ℤ, AEStronglyMeasurable (fun z ↦ uk k z * dbar α z) volume :=
    fun k ↦ ((hvs_meas k).add (hws_meas k)).mul (BOC.continuous_dbar hα1).aestronglyMeasurable
  have hu_tsum_int : ∑' k : ℤ × ℤ, ∫⁻ z, ‖uk k z * dbar α z‖ₑ ≠ ∞ := by
    have hv_L1_K : ∫⁻ z in tsupport α, (∑' k : ℤ × ℤ, ‖vs k z‖ₑ) *
        ENNReal.ofReal (Real.exp (-φ z)) < ∞ := by
      have hv_int_K := integrableOn_compact_of_eLpNorm_mul_exp_lt_top hφ.continuous hp
        hv_norm_meas (hv_norm_lp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp))
        hαc.isCompact
      simp_rw [hv_norm_e]
      obtain ⟨B_nφ, hB_nφ⟩ := hαc.isCompact.exists_bound_of_continuousOn
        hφ.continuous.neg.rexp.continuousOn
      have hle_K : ∫⁻ z in tsupport α, ‖v_norm z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
          ENNReal.ofReal (max B_nφ 0) * ∫⁻ z in tsupport α, ‖v_norm z‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' hαc.isCompact.measurableSet (ae_of_all _ fun z hz ↦ ?_)
        have hexp : Real.exp (-φ z) ≤ max B_nφ 0 :=
          (by simpa [abs_of_pos (Real.exp_pos _)] using hB_nφ z hz :
            Real.exp (-φ z) ≤ B_nφ).trans (le_max_left _ _)
        rw [mul_comm (‖v_norm z‖ₑ)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hexp) zero_le
      exact hle_K.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_int_K.2)
    have hw_L1_K : ∫⁻ z in tsupport α, (∑' k : ℤ × ℤ, ‖ws k z‖ₑ) *
        ENNReal.ofReal (Real.exp (-φ z)) < ∞ := by
      have hconst : ∀ z, (∑' k : ℤ × ℤ, ‖ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) ≤
          ENNReal.ofReal C_w * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume := fun z ↦ by
        rw [← ENNReal.tsum_mul_right]
        exact (tsum_le_tsum (hw_pt_term z)).trans
          (by rw [ENNReal.tsum_mul_left]; exact hw_tsum_top z)
      exact ((setLIntegral_mono_ae' hαc.isCompact.measurableSet
        (ae_of_all _ fun z _ ↦ hconst z)).trans_eq (setLIntegral_const _ _)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp)
          hαc.isCompact.measure_lt_top)
    have huk_pt : ∀ z, ∑' k : ℤ × ℤ, ‖uk k z * dbar α z‖ₑ ≤
        (tsupport α).indicator (fun z ↦ ENNReal.ofReal (max B_dα 0 * max B_φ 0) *
          ((∑' k : ℤ × ℤ, ‖vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) +
            (∑' k : ℤ × ℤ, ‖ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)))) z := fun z ↦ by
      by_cases hz : z ∈ tsupport α
      · rw [indicator_of_mem hz]
        have hBφ : Real.exp (φ z) ≤ max B_φ 0 :=
          (by simpa [abs_of_pos (Real.exp_pos _)] using hB_φ z hz : Real.exp (φ z) ≤ B_φ).trans
            (le_max_left _ _)
        have hterm : ∀ k : ℤ × ℤ, ‖uk k z * dbar α z‖ₑ ≤
            ENNReal.ofReal (max B_dα 0 * max B_φ 0) *
              (‖vs k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) +
                ‖ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z))) := fun k ↦ by
          rw [eNorm_mul, ← ofReal_norm (dbar α z), ← ofReal_norm (uk k z),
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          have hle1 : ‖uk k z‖ * ‖dbar α z‖ ≤ (max B_dα 0 * max B_φ 0) *
              (‖vs k z‖ * Real.exp (-φ z) + ‖ws k z‖ * Real.exp (-φ z)) := by
            calc ‖uk k z‖ * ‖dbar α z‖
                ≤ (‖vs k z‖ + ‖ws k z‖) * (Real.exp (-φ z) * Real.exp (φ z)) * max B_dα 0 := by
                  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
                  exact mul_le_mul (norm_add_le _ _) (hB_dα' z) (norm_nonneg _) (by positivity)
              _ ≤ (‖vs k z‖ + ‖ws k z‖) * (Real.exp (-φ z) * max B_φ 0) * max B_dα 0 := by gcongr
              _ = _ := by ring
          refine (ENNReal.ofReal_le_ofReal hle1).trans_eq ?_
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
            ofReal_norm, ofReal_norm]
        calc ∑' k : ℤ × ℤ, ‖uk k z * dbar α z‖ₑ
            ≤ ∑' k : ℤ × ℤ, ENNReal.ofReal (max B_dα 0 * max B_φ 0) *
                (‖vs k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) +
                  ‖ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z))) := tsum_le_tsum hterm
          _ = _ := by
              rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      · have hd0 : dbar α z = 0 := by
          rw [dbar_eq_boc_dbar]
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hz (BOC.tsupport_dbar_subset α h)
        simp [hz, hd0]
    rw [← lintegral_tsum (fun k ↦ (huk_meas k).eNorm)]
    have hm_v : AEMeasurable
        (fun z ↦ (∑' k : ℤ × ℤ, ‖vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)))
        (volume.restrict (tsupport α)) := by
      simp_rw [hv_norm_e]
      exact (hv_norm_meas.eNorm.mul (ENNReal.continuous_ofReal.measurable.comp
        hφ.continuous.neg.rexp.measurable).aemeasurable).mono_measure Measure.restrict_le_self
    have hlt : ∫⁻ z, ∑' k : ℤ × ℤ, ‖uk k z * dbar α z‖ₑ < ∞ := by
      calc ∫⁻ z, ∑' k : ℤ × ℤ, ‖uk k z * dbar α z‖ₑ
          ≤ ∫⁻ z, (tsupport α).indicator (fun z ↦ ENNReal.ofReal (max B_dα 0 * max B_φ 0) *
              ((∑' k : ℤ × ℤ, ‖vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) +
                (∑' k : ℤ × ℤ, ‖ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)))) z :=
            lintegral_mono huk_pt
        _ = ENNReal.ofReal (max B_dα 0 * max B_φ 0) *
              ((∫⁻ z in tsupport α,
                (∑' k : ℤ × ℤ, ‖vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z))) +
              ∫⁻ z in tsupport α,
                (∑' k : ℤ × ℤ, ‖ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z))) := by
            rw [lintegral_indicator hαc.isCompact.measurableSet,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm_v]
        _ < ∞ :=
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hv_L1_K, hw_L1_K⟩)
    exact hlt.ne
  have hf_meas_k : ∀ k : ℤ × ℤ, AEStronglyMeasurable (fun z ↦ fk k z * α z) volume := fun k ↦
    (hf.indicator (measurableSet_unitSquare k)).mul hα1.continuous.aestronglyMeasurable
  have hf_tsum_int : ∑' k : ℤ × ℤ, ∫⁻ z, ‖fk k z * α z‖ₑ ≠ ∞ := by
    rw [← lintegral_tsum (fun k ↦ (hf_meas_k k).eNorm)]
    have hpt_f : ∀ z, ∑' k : ℤ × ℤ, ‖fk k z * α z‖ₑ =
        (tsupport α).indicator (fun z ↦ ‖f z * α z‖ₑ) z := fun z ↦ by
      by_cases hz : z ∈ tsupport α
      · rw [indicator_of_mem hz]
        obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (iUnion_unitSquare ▸ mem_univ z)
        rw [tsum_eq_single k₀ fun k hk ↦ by
          simp [fk, Set.disjoint_right.mp (pairwise_disjoint_unitSquare hk) hk₀]]
        simp [fk, hk₀]
      · simp [hz, image_eq_zero_of_notMem_tsupport hz]
    simp_rw [hpt_f, lintegral_indicator hαc.isCompact.measurableSet]
    have hf_int_K := integrableOn_compact_of_eLpNorm_mul_exp_lt_top hφ.continuous hp hf hfp
      hαc.isCompact
    obtain ⟨B_α, hB_α⟩ := hαc.isCompact.exists_bound_of_continuousOn hα1.continuous.continuousOn
    have hle_K : ∫⁻ z in tsupport α, ‖f z * α z‖ₑ ≤
        ENNReal.ofReal (max B_α 0) * ∫⁻ z in tsupport α, ‖f z‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' hαc.isCompact.measurableSet (ae_of_all _ fun z hz ↦ ?_)
      rw [eNorm_mul, mul_comm (‖f z‖ₑ), ← ofReal_norm]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal ((hB_α z hz).trans (le_max_left _ _))) zero_le
    exact (hle_K.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int_K.2)).ne
  calc ∫ z, u z * dbar α z
      = ∫ z, ∑' k : ℤ × ℤ, uk k z * dbar α z := by simp_rw [hu_eq]
    _ = ∑' k : ℤ × ℤ, ∫ z, uk k z * dbar α z := integral_tsum huk_meas hu_tsum_int
    _ = ∑' k : ℤ × ℤ, -∫ z, fk k z * α z :=
        tsum_congr fun k ↦ (huk_sol k).2.2 α hα hαc (subset_univ _)
    _ = -∑' k : ℤ × ℤ, ∫ z, fk k z * α z := tsum_neg
    _ = -∫ z, ∑' k : ℤ × ℤ, fk k z * α z := by rw [integral_tsum hf_meas_k hf_tsum_int]
    _ = -∫ z, f z * α z := by simp_rw [← hf_eq]

/-- **Theorem A (Christ [4], p. 251):** For `0 < m ≤ Δφ ≤ M` and any `1 ≤ p ≤ ∞`, the equation
`∂̄u = f` has a weak solution on `ℂ` with `‖u e^{-φ}‖_{L^p} ≤ C ‖f e^{-φ}‖_{L^p}`, where `C`
depends only on `m` and `M`. -/
theorem theoremA_aux (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
          eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
            C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  obtain ⟨C₀, hC₀⟩ := theoremA_smooth m M hm hmM
  refine ⟨Real.toNNReal (Real.exp M) * C₀, fun φ μ hφ p hp f hf hfp ↦ ?_⟩
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, _, _⟩ := exists_smooth_mollification hφ one_pos
  have hfp_ψ : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p volume ≤
      eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
    refine eLpNorm_mono_eNorm
      (hf.mul (Complex.continuous_ofReal.comp hψ_cd.continuous.neg.rexp).aestronglyMeasurable)
      fun z ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr; linarith [(hψ_sub z).1]
  obtain ⟨u, hu_sol, hu_lp_ψ⟩ :=
    hC₀ ψ (hψ_cd.of_le (by simp)) hψ_lap p hp f hf (hfp_ψ.trans_lt hfp)
  refine ⟨u, hu_sol, ?_⟩
  have hu_meas : AEStronglyMeasurable u volume := by
    have := hu_sol.1.aestronglyMeasurable; rwa [Measure.restrict_univ] at this
  have hu_le_φ : eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
      ENNReal.ofReal (Real.exp M) * eLpNorm (fun z ↦ u z * (Real.exp (-ψ z) : ℂ)) p volume := by
    have h1 : eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
        eLpNorm ((Real.exp M : ℝ) • (fun z ↦ u z * (Real.exp (-ψ z) : ℂ))) p volume := by
      refine eLpNorm_mono_eNorm (hu_meas.mul (Complex.continuous_ofReal.comp
        hφ.subharmonic.continuous.neg.rexp).aestronglyMeasurable) fun z ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-φ z) ≤ Real.exp M * Real.exp (-ψ z) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(hψ_sub z).2])
      exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_eq (by ring)
    refine h1.trans_eq ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_coe : ((Real.toNNReal (Real.exp M) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.exp M) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le]
  refine hu_le_φ.trans ((mul_le_mul_of_nonneg_left
    (hu_lp_ψ.trans (mul_le_mul_of_nonneg_left hfp_ψ zero_le)) zero_le).trans_eq ?_)
  rw [ENNReal.coe_mul, hexp_coe, mul_assoc]

end BD
