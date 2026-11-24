import BeurlingDensity.Translations.LaplaceAux

/-!
# M05 Weak-Limit & Arzelà–Ascoli Helpers (`BeurlingDensity.Translations.WeakLimitAux`)

Nonnegative smooth `L^1` approximation, Riesz measure construction, and Arzelà–Ascoli extraction.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

lemma exists_smooth_compact_nonneg_L1_close {f : ℂ → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ z, 0 ≤ f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ z, 0 ≤ χ z) ∧
      ∫ z, |f z - χ z| < ε := by
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨g, hgc, hg_norm, hg_cont, _⟩ :=
    (memLp_one_iff_integrable.mpr hf).exists_hasCompactSupport_eLpNorm_sub_le
      (by simp : (1 : ℝ≥0∞) ≠ ∞) hε2
  have hfg_int : Integrable (fun z ↦ f z - g z) volume :=
    hf.sub (hg_cont.integrable_of_hasCompactSupport hgc)
  have hfg_le : ∫ z, |f z - g z| ≤ ε / 2 := by
    have h_en : ENNReal.ofReal (∫ z, |f z - g z|) ≤ ENNReal.ofReal (ε / 2) := by
      calc ENNReal.ofReal (∫ z, |f z - g z|)
          = ∫⁻ z, ENNReal.ofReal |f z - g z| :=
            ofReal_integral_eq_lintegral_ofReal hfg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        _ = ∫⁻ z, ‖f z - g z‖ₑ := by
            refine lintegral_congr fun z ↦ (Real.eNorm_eq_ofReal_abs _).symm
        _ = eLpNorm (f - g) 1 volume :=
            (eLpNorm_one_eq_lintegral_eNorm hfg_int.aestronglyMeasurable).symm
        _ ≤ ENNReal.ofReal (ε / 2) := hg_norm
    exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp h_en
  let gp : ℂ → ℝ := fun z ↦ max (g z) 0
  have hgp_cont : Continuous gp := hg_cont.max continuous_const
  have hgp_cs : HasCompactSupport gp := by
    refine HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun z hz ↦ ?_
    by_contra hnt
    have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport hnt
    exact hz (by simp [gp, hgz])
  have hgp_nn : ∀ z, 0 ≤ gp z := fun z ↦ le_max_right _ _
  have hfgp_int : Integrable (fun z ↦ |f z - gp z|) volume :=
    (hf.sub (hgp_cont.integrable_of_hasCompactSupport hgp_cs)).abs
  have hfgp_le : ∫ z, |f z - gp z| ≤ ε / 2 := by
    refine (integral_mono hfgp_int hfg_int.abs fun z ↦ ?_).trans hfg_le
    by_cases hgz : 0 ≤ g z
    · simp [gp, max_eq_left hgz]
    · push Not at hgz
      simp only [gp, max_eq_right hgz.le, sub_zero, abs_of_nonneg (hf0 z)]
      rw [abs_of_nonneg (by linarith [hf0 z])]
      linarith
  obtain ⟨R, hR⟩ := hgp_cs.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 0 + 1
  have hR_sub : tsupport gp ⊆ closedBall (0 : ℂ) R' :=
    hR.trans (closedBall_subset_closedBall (le_trans (le_max_left R 0) (by linarith)))
  let M_vol : ℝ := Real.pi * (R' + 1) ^ 2 + 1
  have hM_vol : 0 < M_vol := by positivity
  let τ : ℝ := (ε / 4) / M_vol
  have hτ : 0 < τ := div_pos (by linarith) hM_vol
  have huc := hgp_cs.uniformContinuous_of_continuous hgp_cont
  obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuous_iff.mp huc τ hτ
  let δ : ℝ := min 1 (δ₀ / 2)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_lt : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have ha : 0 < (δ / 2) ^ 2 := by positivity
  have hab : (δ / 2) ^ 2 < δ ^ 2 := by nlinarith
  set η : ℂ → ℝ := BOC.kernel ((δ / 2) ^ 2) (δ ^ 2)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := BOC.contDiff_kernel _ _
  have hη_cs : HasCompactSupport η := hasCompactSupport_kernel hab
  have hη_nn : ∀ u, 0 ≤ η u := BOC.kernel_nonneg ha hab
  have hη_int1 : ∫ u, η u = 1 := BOC.integral_kernel ha hab
  let χ : ℂ → ℝ := fun z ↦ ∫ w, gp w * η (z - w)
  have hχ_eq : χ = MeasureTheory.convolution gp η (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext z; simp [χ, MeasureTheory.convolution]
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := by
    rw [hχ_eq]
    exact hη_cs.contDiff_convolution_right (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
      hgp_cont.locallyIntegrable hη_cd
  have hχ_zero : ∀ z, z ∉ ball (0 : ℂ) (R' + 1) → χ z = 0 := fun z hz ↦ by
    rw [mem_ball, dist_zero_right, not_lt] at hz
    have hzw : ∀ w, gp w * η (z - w) = 0 := fun w ↦ by
      by_cases hw : w ∈ tsupport gp
      · have hwR : ‖w‖ ≤ R' := by simpa [mem_closedBall, dist_zero_right] using hR_sub hw
        have hnorm : δ ≤ ‖z - w‖ := by
          have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := norm_le_norm_sub_add z w
          linarith
        have hη0 : η (z - w) = 0 := BOC.kernel_eq_zero hab (by gcongr)
        simp [hη0]
      · simp [image_eq_zero_of_notMem_tsupport hw]
    simp [χ, hzw]
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R' + 1))
      fun z hz ↦ by
        by_contra hnb
        exact hz (hχ_zero z fun hb ↦ hnb (ball_subset_closedBall hb))
  have hχ_nn : ∀ z, 0 ≤ χ z := fun z ↦ integral_nonneg fun w ↦ mul_nonneg (hgp_nn w) (hη_nn _)
  have hgp_zero : ∀ z, z ∉ ball (0 : ℂ) (R' + 1) → gp z = 0 := fun z hz ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hz (closedBall_subset_ball (by linarith : R' < R' + 1) (hR_sub hmem))
  have hη_int_z : ∀ z : ℂ, ∫ w, η (z - w) = 1 := fun z ↦ by
    have heq : (fun w ↦ η (z - w)) = fun w ↦ η (w - z) := by
      ext w; simp [η, BOC.kernel, norm_sub_rev]
    rw [heq, integral_sub_right_eq_self η z, hη_int1]
  have h_pt : ∀ z, |gp z - χ z| ≤ (ball (0 : ℂ) (R' + 1)).indicator (fun _ ↦ τ) z := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) (R' + 1)
    · rw [indicator_of_mem hz]
      have h_int_p : Integrable (fun w ↦ gp w * η (z - w)) volume :=
        (hgp_cont.mul (hη_cd.continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (hasCompactSupport_sub_left hη_cs z).mul_left
      have h_int_c : Integrable (fun w ↦ gp z * η (z - w)) volume :=
        (continuous_const.mul (hη_cd.continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (hasCompactSupport_sub_left hη_cs z).mul_left
      have hdiff : gp z - χ z = ∫ w, (gp z - gp w) * η (z - w) := by
        conv_lhs => rw [← mul_one (gp z), ← hη_int_z z, ← integral_const_mul]
        rw [← integral_sub h_int_c h_int_p]
        congr 1; ext w; ring
      have hτ_int : Integrable (fun w ↦ τ * η (z - w)) volume :=
        (continuous_const.mul (hη_cd.continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (hasCompactSupport_sub_left hη_cs z).mul_left
      rw [hdiff]
      calc |∫ w, (gp z - gp w) * η (z - w)|
          ≤ ∫ w, |(gp z - gp w) * η (z - w)| := abs_integral_le_integral_abs
        _ ≤ ∫ w, τ * η (z - w) := by
            refine integral_mono (by simpa [sub_mul] using (h_int_c.sub h_int_p).abs)
              hτ_int fun w ↦ ?_
            rw [abs_mul, abs_of_nonneg (hη_nn _)]
            by_cases hw : dist z w < δ
            · exact mul_le_mul_of_nonneg_right (le_of_lt (hδ₀_uc (hw.trans hδ_lt))) (hη_nn _)
            · rw [not_lt, dist_eq_norm] at hw
              have hη0 : η (z - w) = 0 := BOC.kernel_eq_zero hab (by gcongr)
              simp [hη0]
        _ = τ := by rw [integral_const_mul, hη_int_z z, mul_one]
    · rw [indicator_of_notMem hz, hgp_zero z hz, hχ_zero z hz, sub_self, abs_zero]
  have hgpχ_int : Integrable (fun z ↦ |gp z - χ z|) volume :=
    ((hgp_cont.sub hχ_cd.continuous).integrable_of_hasCompactSupport (hgp_cs.sub hχ_cs)).abs
  have hind_int : Integrable ((ball (0 : ℂ) (R' + 1)).indicator (fun _ ↦ τ)) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hgpχ_le : ∫ z, |gp z - χ z| < ε / 2 := by
    calc ∫ z, |gp z - χ z|
        ≤ ∫ z, (ball (0 : ℂ) (R' + 1)).indicator (fun _ ↦ τ) z :=
          integral_mono hgpχ_int hind_int h_pt
      _ = (volume (ball (0 : ℂ) (R' + 1))).toReal * τ := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real]
      _ = Real.pi * (R' + 1) ^ 2 * τ := by
          rw [BOC.volume_ball_complex (0 : ℂ) (by positivity),
            ENNReal.toReal_ofReal (by positivity)]
      _ < M_vol * τ := by nlinarith [hτ]
      _ = ε / 4 := by dsimp [τ]; field_simp [hM_vol.ne']
      _ < ε / 2 := by linarith
  have h_tri : Integrable (fun z ↦ |f z - gp z| + |gp z - χ z|) volume := hfgp_int.add hgpχ_int
  have hfχ_int : Integrable (fun z ↦ |f z - χ z|) volume :=
    (hf.sub (hχ_cd.continuous.integrable_of_hasCompactSupport hχ_cs)).abs
  refine ⟨χ, hχ_cd, hχ_cs, hχ_nn, ?_⟩
  calc ∫ z, |f z - χ z|
      ≤ ∫ z, (|f z - gp z| + |gp z - χ z|) := by
        refine integral_mono hfχ_int h_tri fun z ↦ ?_
        calc |f z - χ z| = |(f z - gp z) + (gp z - χ z)| := by ring_nf
          _ ≤ |f z - gp z| + |gp z - χ z| := abs_add_le _ _
    _ = (∫ z, |f z - gp z|) + ∫ z, |gp z - χ z| := integral_add hfgp_int hgpχ_int
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

lemma exists_smooth_compact_L1_close {f : ℂ → ℝ} (hf : Integrable f volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ ∫ z, |f z - χ z| < ε := by
  let fp : ℂ → ℝ := fun z ↦ max (f z) 0
  let fm : ℂ → ℝ := fun z ↦ max (-f z) 0
  have hfp_int : Integrable fp volume := hf.pos_part
  have hfm_int : Integrable fm volume := hf.neg_part
  obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, _, hχ₁_lt⟩ := exists_smooth_compact_nonneg_L1_close hfp_int
    (fun z ↦ le_max_right _ _) (half_pos hε)
  obtain ⟨χ₂, hχ₂_cd, hχ₂_cs, _, hχ₂_lt⟩ := exists_smooth_compact_nonneg_L1_close hfm_int
    (fun z ↦ le_max_right _ _) (half_pos hε)
  refine ⟨χ₁ - χ₂, hχ₁_cd.sub hχ₂_cd, hχ₁_cs.sub hχ₂_cs, ?_⟩
  have h_sub_int : Integrable (fun z ↦ |f z - (χ₁ z - χ₂ z)|) volume :=
    (hf.sub ((hχ₁_cd.continuous.sub hχ₂_cd.continuous).integrable_of_hasCompactSupport
      (hχ₁_cs.sub hχ₂_cs))).abs
  have h1_int : Integrable (fun z ↦ |fp z - χ₁ z|) volume :=
    (hfp_int.sub (hχ₁_cd.continuous.integrable_of_hasCompactSupport hχ₁_cs)).abs
  have h2_int : Integrable (fun z ↦ |fm z - χ₂ z|) volume :=
    (hfm_int.sub (hχ₂_cd.continuous.integrable_of_hasCompactSupport hχ₂_cs)).abs
  calc ∫ z, |f z - (χ₁ - χ₂) z|
      ≤ ∫ z, (|fp z - χ₁ z| + |fm z - χ₂ z|) := by
        refine integral_mono h_sub_int (h1_int.add h2_int) fun z ↦ ?_
        have hfpm : f z = fp z - fm z := by
          dsimp [fp, fm]
          rcases le_total 0 (f z) with h | h <;> simp [h]
        have heq : f z - (χ₁ - χ₂) z = (fp z - χ₁ z) - (fm z - χ₂ z) := by
          simp only [Pi.sub_apply]; linarith
        rw [heq]
        exact abs_sub _ _
    _ = (∫ z, |fp z - χ₁ z|) + ∫ z, |fm z - χ₂ z| := integral_add h1_int h2_int
    _ < ε / 2 + ε / 2 := add_lt_add hχ₁_lt hχ₂_lt
    _ = ε := add_halves ε

lemma phiTrans_isBoundedLapWeight_aux {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    IsBoundedLapWeight (phiTrans μ ζ) (translateMeasure μ ζ) m M := by
  refine ⟨⟨continuous_phiTrans hφ ζ, isLocallyFiniteMeasure_translateMeasure hφ ζ, ?_⟩,
    hφ.hm, hφ.hmM, fun E hE ↦ le_translateMeasure hφ ζ hE, fun E hE ↦ translateMeasure_le hφ ζ hE⟩
  intro χ hχ hχc
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hχlap_cont : Continuous (paperLap χ) := continuous_paperLap hχ2
  have hχlap_csupp : HasCompactSupport (paperLap χ) := hasCompactSupport_paperLap hχc
  have hχlap_int : Integrable (paperLap χ) volume :=
    hχlap_cont.integrable_of_hasCompactSupport hχlap_csupp
  obtain ⟨R, hR⟩ := hχlap_csupp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hM : 0 ≤ M := (hφ.hm.trans_le hφ.hmM).le
  let A₀ : ℝ := max 1 (max R 0)
  let B₀ : ℝ := M * (500 * Real.pi * A₀ ^ 2 * (1 + Real.log A₀))
  have hB₀_nonneg : 0 ≤ B₀ := by
    dsimp only [B₀, A₀]
    have hA1 : 1 ≤ max 1 (max R 0) := le_max_left 1 _
    have hAl : 0 ≤ Real.log (max 1 (max R 0)) := Real.log_nonneg hA1
    positivity
  have hB₀ : ∀ z ∈ closedBall (0 : ℂ) R,
      ∫⁻ w, ENNReal.ofReal |phiKernel z w| ∂(translateMeasure μ ζ) ≤ ENNReal.ofReal B₀ := by
    intro z hz
    refine (lintegral_abs_phiKernel_translateMeasure_le hφ ζ z).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mem_closedBall, dist_zero_right] at hz
    have hzR : ‖z‖ ≤ max R 0 := hz.trans (le_max_left R 0)
    have hAz : max 1 ‖z‖ ≤ A₀ := max_le_max_left 1 hzR
    have h1 : 1 ≤ max 1 ‖z‖ := le_max_left 1 ‖z‖
    have hl : 0 ≤ Real.log (max 1 ‖z‖) := Real.log_nonneg h1
    dsimp only [B₀]
    gcongr
  have hloc := isLocallyFiniteMeasure_translateMeasure hφ ζ
  have h_prod_meas : AEStronglyMeasurable (Function.uncurry fun z w ↦ phiKernel z w * paperLap χ z)
      (volume.prod (translateMeasure μ ζ)) :=
    (measurable_phiKernel_uncurry.mul
      (hχlap_cont.measurable.comp measurable_fst)).aestronglyMeasurable
  have hprod_int : Integrable (Function.uncurry fun z w ↦ phiKernel z w * paperLap χ z)
      (volume.prod (translateMeasure μ ζ)) := by
    rw [integrable_prod_iff h_prod_meas]
    refine ⟨Filter.Eventually.of_forall fun z ↦
      (integrable_phiKernel_translateMeasure hφ ζ z).mul_const (paperLap χ z), ?_⟩
    have h_dom : Integrable (fun z : ℂ ↦ B₀ * |paperLap χ z|) volume :=
      hχlap_int.abs.const_mul B₀
    refine h_dom.mono h_prod_meas.norm.integral_prod_right' (Filter.Eventually.of_forall fun z ↦ ?_)
    have hnn : 0 ≤ ∫ w, ‖phiKernel z w * paperLap χ z‖ ∂(translateMeasure μ ζ) :=
      integral_nonneg fun _ ↦ norm_nonneg _
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB₀_nonneg (abs_nonneg _))]
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · have h_en : ENNReal.ofReal (∫ w, ‖phiKernel z w * paperLap χ z‖ ∂(translateMeasure μ ζ)) ≤
          ENNReal.ofReal (B₀ * |paperLap χ z|) := by
        calc ENNReal.ofReal (∫ w, ‖phiKernel z w * paperLap χ z‖ ∂(translateMeasure μ ζ))
            = ∫⁻ w, ENNReal.ofReal ‖phiKernel z w * paperLap χ z‖ ∂(translateMeasure μ ζ) := by
              have hi :=
                ((integrable_phiKernel_translateMeasure hφ ζ z).mul_const (paperLap χ z)).norm
              rw [← ofReal_integral_eq_lintegral_ofReal hi
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
          _ = ENNReal.ofReal |paperLap χ z| *
                ∫⁻ w, ENNReal.ofReal |phiKernel z w| ∂(translateMeasure μ ζ) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun w ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
          _ ≤ ENNReal.ofReal |paperLap χ z| * ENNReal.ofReal B₀ := by gcongr; exact hB₀ z hz
          _ = ENNReal.ofReal (B₀ * |paperLap χ z|) := by
              rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB₀_nonneg (abs_nonneg _))).mp h_en
    · have hz0 : paperLap χ z = 0 := by
        by_contra hne
        exact hz (hR (subset_tsupport _ hne))
      simp [hz0]
  have hswap := integral_integral_swap hprod_int
  calc ∫ z, phiTrans μ ζ z * paperLap χ z
      = (2 / Real.pi) * ∫ z, ∫ w, phiKernel z w * paperLap χ z ∂(translateMeasure μ ζ) := by
        unfold phiTrans
        rw [← integral_const_mul]
        congr 1; ext z
        rw [mul_assoc, ← integral_mul_const]
    _ = (2 / Real.pi) * ∫ w, (∫ z, phiKernel z w * paperLap χ z) ∂(translateMeasure μ ζ) := by
        exact congrArg (2 / Real.pi * ·) hswap
    _ = ∫ w, ((2 / Real.pi) * ∫ z, phiKernel z w * paperLap χ z) ∂(translateMeasure μ ζ) := by
        rw [← integral_const_mul]
    _ = ∫ w, χ w ∂(translateMeasure μ ζ) := by
        refine integral_congr_ae ?_
        have hne0 : ({(0 : ℂ)} : Set ℂ)ᶜ ∈ ae (translateMeasure μ ζ) := by
          rw [mem_ae_iff, compl_compl]; exact translateMeasure_singleton hφ ζ 0
        filter_upwards [hne0] with w hw
        exact integral_phiKernel_mul_lap (fun h ↦ hw (mem_singleton_iff.mpr h)) hχ hχc

lemma exists_subseq_phiTrans_closedBall {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (N : ℕ) (b : ℕ → ℂ) :
    ∃ (τ : ℕ → ℕ) (g : C(closedBall (0 : ℂ) (N + 1), ℝ)), StrictMono τ ∧
      Tendsto (fun j ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun z : closedBall (0 : ℂ) (N + 1) ↦ phiTrans μ (b (τ j)) z.1,
          (continuous_phiTrans hφ (b (τ j))).comp continuous_subtype_val⟩)
        atTop (𝓝 (BoundedContinuousFunction.mkOfCompact g)) := by
  let K : Set ℂ := closedBall (0 : ℂ) (N + 1 : ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (N + 1 : ℝ))
  obtain ⟨C, hC_pos, hC⟩ := phiTrans_growth_aux hφ
  obtain ⟨L, hL_pos, hL⟩ := phiTrans_equicontinuous_aux hφ (by positivity : (0 : ℝ) < N + 1)
  let B : ℝ := C * M * (1 + (N + 1 : ℝ) ^ 2 * Real.log (max 1 (N + 1 : ℝ)))
  have h_bd : ∀ j (z : K), |phiTrans μ (b j) z.1| ≤ B := fun j z ↦ by
    have hzK : ‖z.1‖ ≤ N + 1 := mem_closedBall_zero_iff.mp z.2
    have h1 : 1 ≤ max 1 ‖z.1‖ := le_max_left 1 _
    have h2 : max 1 ‖z.1‖ ≤ max 1 (N + 1 : ℝ) := max_le_max_left 1 hzK
    have hl : 0 ≤ Real.log (max 1 ‖z.1‖) := Real.log_nonneg h1
    have hM0 : 0 ≤ M := (hφ.hm.trans_le hφ.hmM).le
    refine (hC (b j) z.1).trans ?_
    dsimp [B]
    gcongr
  let F : ℕ → BoundedContinuousFunction K ℝ := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun z : K ↦ phiTrans μ (b j) z.1, (continuous_phiTrans hφ (b j)).comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction K ℝ) := Set.range F
  have h_in_s : ∀ (f : BoundedContinuousFunction K ℝ) (x : K), f ∈ A → f x ∈ Icc (-B) B := by
    rintro _ x ⟨j, rfl⟩
    exact abs_le.mp (h_bd j x)
  have h_eq : Equicontinuous ((↑) : A → K → ℝ) := by
    refine (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_).equicontinuous
    refine ⟨ε / L, div_pos hε hL_pos, fun x y hxy f ↦ ?_⟩
    obtain ⟨j, hj⟩ := f.2
    rw [← hj]
    have hdist : dist (F j x) (F j y) ≤ L * dist x.1 y.1 := hL (b j) x.1 y.1 x.2 y.2
    have hxy' : dist x.1 y.1 < ε / L := hxy
    calc dist (F j x) (F j y) ≤ L * dist x.1 y.1 := hdist
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hxy' hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  have h_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A h_in_s h_eq
  obtain ⟨g, _, τ, hτ, hlim⟩ := h_comp.isSeqCompact fun j ↦ subset_closure ⟨j, rfl⟩
  let g_cont : C(K, ℝ) := g.toContinuousMap
  refine ⟨τ, g_cont, hτ, ?_⟩
  have h_eq_g : BoundedContinuousFunction.mkOfCompact g_cont = g := by
    ext x; rfl
  rwa [h_eq_g]

/-- Internal helper definition. -/
noncomputable def phiTransClosedBallStep {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (N : ℕ) (b : ℕ → ℂ) :
    Σ' (τ : ℕ → ℕ) (g : C(closedBall (0 : ℂ) (N + 1), ℝ)),
      StrictMono τ ∧ Tendsto (fun j ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun z : closedBall (0 : ℂ) (N + 1) ↦ phiTrans μ (b (τ j)) z.1,
          (continuous_phiTrans hφ (b (τ j))).comp continuous_subtype_val⟩)
        atTop (𝓝 (BoundedContinuousFunction.mkOfCompact g)) :=
  ⟨Classical.choose (exists_subseq_phiTrans_closedBall hφ N b),
    Classical.choose (Classical.choose_spec (exists_subseq_phiTrans_closedBall hφ N b)),
    Classical.choose_spec (Classical.choose_spec (exists_subseq_phiTrans_closedBall hφ N b))⟩

/-- Internal helper definition. -/
noncomputable def phiTransDiagBuild {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (a : ℕ → ℂ) :
    ∀ N : ℕ, Σ' (σ : ℕ → ℕ) (g : C(closedBall (0 : ℂ) (N + 1), ℝ)),
      StrictMono σ ∧ Tendsto (fun j ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun z : closedBall (0 : ℂ) (N + 1) ↦ phiTrans μ (a (σ j)) z.1,
          (continuous_phiTrans hφ (a (σ j))).comp continuous_subtype_val⟩)
        atTop (𝓝 (BoundedContinuousFunction.mkOfCompact g))
  | 0 => phiTransClosedBallStep hφ 0 a
  | N + 1 =>
      let prev := phiTransDiagBuild hφ a N
      let next := phiTransClosedBallStep hφ (N + 1) (fun j ↦ a (prev.1 j))
      ⟨prev.1 ∘ next.1, next.2.1, prev.2.2.1.comp next.2.2.1, next.2.2.2⟩

/-- Internal helper definition. -/
noncomputable def phiTransTailMap {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (a : ℕ → ℂ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | d + 1 => phiTransTailMap hφ a N d ∘
      (phiTransClosedBallStep hφ (N + d + 1) (fun j ↦ a ((phiTransDiagBuild hφ a (N + d)).1 j))).1


end BD
