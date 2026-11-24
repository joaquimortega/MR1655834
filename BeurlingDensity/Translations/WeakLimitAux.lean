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

lemma exists_isBoundedLapWeight_of_tendstoLocallyUniformly_aux
    {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ} (hφ : IsBoundedLapWeight φ μ m M)
    {a : ℕ → ℂ} {ψ : ℂ → ℝ}
    (hψ : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ν : Measure ℂ, IsBoundedLapWeight ψ ν m M := by
  have hψ_cont : Continuous ψ :=
    hψ.continuous (Eventually.of_forall fun j ↦ continuous_phiTrans hφ (a j)).frequently
  have hM0 : 0 ≤ M := (hφ.hm.trans_le hφ.hmM).le
  let Λ : (ℂ → ℝ) → ℝ := fun χ ↦ ∫ z, ψ z * paperLap χ z
  have hΛ_tendsto : ∀ {χ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      Tendsto (fun j ↦ ∫ z, χ z ∂(translateMeasure μ (a j))) atTop (𝓝 (Λ χ)) := by
    intro χ hχ hχc
    have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
    have hχlap_cont : Continuous (paperLap χ) := continuous_paperLap hχ2
    have hχlap_cs : HasCompactSupport (paperLap χ) := hasCompactSupport_paperLap hχc
    have hχlap_int : Integrable (fun z ↦ |paperLap χ z|) volume :=
      (hχlap_cont.integrable_of_hasCompactSupport hχlap_cs).abs
    have h_eq : ∀ j, ∫ z, χ z ∂(translateMeasure μ (a j)) =
        ∫ z, phiTrans μ (a j) z * paperLap χ z := fun j ↦
      ((phiTrans_isBoundedLapWeight_aux hφ (a j)).subharmonic.laplacian_eq χ hχ hχc).symm
    simp_rw [h_eq]
    have hψ_on : TendstoLocallyUniformlyOn (fun j ↦ phiTrans μ (a j)) ψ atTop
        (tsupport (paperLap χ)) :=
      (tendstoLocallyUniformlyOn_univ.mpr hψ).mono (subset_univ _)
    have hunif :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hχlap_cs.isCompact).mp hψ_on
    rw [Metric.tendsto_atTop]
    intro ε hε
    let I : ℝ := ∫ z, |paperLap χ z|
    have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
    let δ : ℝ := ε / (I + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif δ hδ)
    refine ⟨N, fun j hj ↦ ?_⟩
    have hi1 : Integrable (fun z ↦ phiTrans μ (a j) z * paperLap χ z) volume :=
      ((continuous_phiTrans hφ (a j)).mul hχlap_cont).integrable_of_hasCompactSupport
        hχlap_cs.mul_left
    have hi2 : Integrable (fun z ↦ ψ z * paperLap χ z) volume :=
      (hψ_cont.mul hχlap_cont).integrable_of_hasCompactSupport hχlap_cs.mul_left
    rw [Real.dist_eq, ← integral_sub hi1 hi2]
    have h_pt : ∀ z, |phiTrans μ (a j) z * paperLap χ z - ψ z * paperLap χ z| ≤
        δ * |paperLap χ z| := fun z ↦ by
      by_cases hz : z ∈ tsupport (paperLap χ)
      · have hdist : dist (ψ z) (phiTrans μ (a j) z) < δ := hN j hj z hz
        rw [dist_comm, Real.dist_eq] at hdist
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right hdist.le (abs_nonneg _)
      · have hz0 : paperLap χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hz0]
    calc |∫ z, (phiTrans μ (a j) z * paperLap χ z - ψ z * paperLap χ z)|
        ≤ ∫ z, |phiTrans μ (a j) z * paperLap χ z - ψ z * paperLap χ z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, δ * |paperLap χ z| :=
          integral_mono (hi1.sub hi2).abs (hχlap_int.const_mul δ) h_pt
      _ = δ * I := integral_const_mul δ _
      _ < ε := by
          dsimp [δ]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
  have hΛ_bound : ∀ {χ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      |Λ χ| ≤ M * ∫ z, |χ z| := by
    intro χ hχ hχc
    have hχ_int : Integrable (fun z ↦ |χ z|) volume :=
      (hχ.continuous.integrable_of_hasCompactSupport hχc).abs
    have hle : ∀ j, |∫ z, χ z ∂(translateMeasure μ (a j))| ≤ M * ∫ z, |χ z| := fun j ↦ by
      have := isLocallyFiniteMeasure_translateMeasure hφ (a j)
      have hχ_intj : Integrable χ (translateMeasure μ (a j)) :=
        hχ.continuous.integrable_of_hasCompactSupport hχc
      calc |∫ z, χ z ∂(translateMeasure μ (a j))|
          ≤ ∫ z, |χ z| ∂(translateMeasure μ (a j)) := abs_integral_le_integral_abs
        _ ≤ M * ∫ z, |χ z| := by
            have h_en : ENNReal.ofReal (∫ z, |χ z| ∂(translateMeasure μ (a j))) ≤
                ENNReal.ofReal (M * ∫ z, |χ z|) := by
              calc ENNReal.ofReal (∫ z, |χ z| ∂(translateMeasure μ (a j)))
                  = ∫⁻ z, ENNReal.ofReal |χ z| ∂(translateMeasure μ (a j)) :=
                    ofReal_integral_eq_lintegral_ofReal hχ_intj.abs
                      (ae_of_all _ fun _ ↦ abs_nonneg _)
                _ ≤ ∫⁻ z, ENNReal.ofReal |χ z| ∂(ENNReal.ofReal M • volume) :=
                    lintegral_mono' (translateMeasure_le_smul hφ (a j)) le_rfl
                _ = ENNReal.ofReal M * ∫⁻ z, ENNReal.ofReal |χ z| := by
                    rw [lintegral_smul_measure, smul_eq_mul]
                _ = ENNReal.ofReal M * ENNReal.ofReal (∫ z, |χ z|) := by
                    rw [ofReal_integral_eq_lintegral_ofReal hχ_int
                      (ae_of_all _ fun _ ↦ abs_nonneg _)]
                _ = ENNReal.ofReal (M * ∫ z, |χ z|) := (ENNReal.ofReal_mul hM0).symm
            exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0
              (integral_nonneg fun _ ↦ abs_nonneg _))).mp h_en
    exact le_of_tendsto ((hΛ_tendsto hχ hχc).abs) (Eventually.of_forall hle)
  have hΛ_pos_bounds : ∀ {χ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      (∀ z, 0 ≤ χ z) → m * (∫ z, χ z) ≤ Λ χ ∧ Λ χ ≤ M * ∫ z, χ z := by
    intro χ hχ hχc hχ0
    have hχ_int : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχc
    have h_en : ∀ j, m * (∫ z, χ z) ≤ ∫ z, χ z ∂(translateMeasure μ (a j)) ∧
        ∫ z, χ z ∂(translateMeasure μ (a j)) ≤ M * ∫ z, χ z := fun j ↦ by
      have := isLocallyFiniteMeasure_translateMeasure hφ (a j)
      have hχ_intj : Integrable χ (translateMeasure μ (a j)) :=
        hχ.continuous.integrable_of_hasCompactSupport hχc
      have hm_le : ENNReal.ofReal m • volume ≤ translateMeasure μ (a j) :=
        Measure.le_iff.mpr fun E hE ↦ by
          rw [smul_apply, smul_eq_mul]; exact le_translateMeasure hφ (a j) hE
      have h1 := lintegral_mono' hm_le (le_refl fun z ↦ ENNReal.ofReal (χ z))
      have h2 := lintegral_mono' (translateMeasure_le_smul hφ (a j))
        (le_refl fun z ↦ ENNReal.ofReal (χ z))
      rw [lintegral_smul_measure, smul_eq_mul] at h1 h2
      rw [← ofReal_integral_eq_lintegral_ofReal hχ_int (ae_of_all _ hχ0),
        ← ofReal_integral_eq_lintegral_ofReal hχ_intj (ae_of_all _ hχ0)] at h1 h2
      rw [← ENNReal.ofReal_mul hφ.hm.le] at h1
      rw [← ENNReal.ofReal_mul hM0] at h2
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (integral_nonneg hχ0)).mp h1,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 (integral_nonneg hχ0))).mp h2⟩
    exact ⟨ge_of_tendsto (hΛ_tendsto hχ hχc) (Eventually.of_forall fun j ↦ (h_en j).1),
      le_of_tendsto (hΛ_tendsto hχ hχc) (Eventually.of_forall fun j ↦ (h_en j).2)⟩
  have hΛ_add : ∀ {χ₁ χ₂ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ₁ → HasCompactSupport χ₁ →
      ContDiff ℝ (⊤ : ℕ∞) χ₂ → HasCompactSupport χ₂ → Λ (χ₁ + χ₂) = Λ χ₁ + Λ χ₂ := by
    intro χ₁ χ₂ h₁ h₁c h₂ h₂c
    have h₁lap : Integrable (fun z ↦ ψ z * paperLap χ₁ z) volume :=
      (hψ_cont.mul (continuous_paperLap (h₁.of_le (by simp)))).integrable_of_hasCompactSupport
        (hasCompactSupport_paperLap h₁c).mul_left
    have h₂lap : Integrable (fun z ↦ ψ z * paperLap χ₂ z) volume :=
      (hψ_cont.mul (continuous_paperLap (h₂.of_le (by simp)))).integrable_of_hasCompactSupport
        (hasCompactSupport_paperLap h₂c).mul_left
    have hlap_eq : ∀ z, paperLap (χ₁ + χ₂) z = paperLap χ₁ z + paperLap χ₂ z := fun z ↦ by
      rw [paperLap_eq_boc_lap]
      change BOC.lap (fun w ↦ χ₁ w + χ₂ w) z = _
      rw [BOC.lap_add ((h₁.of_le (by simp)).contDiffAt) ((h₂.of_le (by simp)).contDiffAt),
        ← paperLap_eq_boc_lap, ← paperLap_eq_boc_lap]
    dsimp only [Λ]
    simp_rw [hlap_eq, mul_add]
    exact integral_add h₁lap h₂lap
  have hΛ_smul : ∀ (c : ℝ) {χ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      Λ (fun z ↦ c * χ z) = c * Λ χ := by
    intro c χ hχ _
    have hlap_eq : ∀ z, paperLap (fun w ↦ c * χ w) z = c * paperLap χ z := fun z ↦ by
      rw [paperLap_eq_boc_lap, BOC.lap_const_mul c ((hχ.of_le (by simp)).contDiffAt),
        ← paperLap_eq_boc_lap]
    dsimp only [Λ]
    simp_rw [hlap_eq, show ∀ z, ψ z * (c * paperLap χ z) = c * (ψ z * paperLap χ z) from
      fun _ ↦ by ring]
    exact integral_const_mul c _
  let approx (f : ℂ → ℝ) (hf : Integrable f volume) (n : ℕ) : ℂ → ℝ :=
    Classical.choose (exists_smooth_compact_L1_close hf (by positivity : (0 : ℝ) < 1 / (n + 1)))
  have happrox_spec (f : ℂ → ℝ) (hf : Integrable f volume) (n : ℕ) :
      ContDiff ℝ (⊤ : ℕ∞) (approx f hf n) ∧ HasCompactSupport (approx f hf n) ∧
        ∫ z, |f z - approx f hf n z| < 1 / (n + 1 : ℝ) :=
    Classical.choose_spec
      (exists_smooth_compact_L1_close hf (by positivity : (0 : ℝ) < 1 / (n + 1)))
  let Λbar : (ℂ → ℝ) → ℝ := fun f ↦ by
    classical
    exact if hf : Integrable f volume then limUnder atTop (fun n ↦ Λ (approx f hf n)) else 0
  have hΛbar_tendsto : ∀ {f : ℂ → ℝ} (hf : Integrable f volume) {χ : ℕ → ℂ → ℝ},
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) → (∀ n, HasCompactSupport (χ n)) →
      Tendsto (fun n ↦ ∫ z, |f z - χ n z|) atTop (𝓝 0) →
      Tendsto (fun n ↦ Λ (χ n)) atTop (𝓝 (Λbar f)) := by
    intro f hf χ hχ_cd hχ_cs hχ_lim
    have hcauchy : CauchySeq (fun n ↦ Λ (χ n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rw [Metric.tendsto_atTop] at hχ_lim
      obtain ⟨N, hN⟩ := hχ_lim (ε / (2 * (M + 1))) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm_lt : ∫ z, |f z - χ m z| < ε / (2 * (M + 1)) := by
        have hnn : 0 ≤ ∫ z, |f z - χ m z| := integral_nonneg fun _ ↦ abs_nonneg _
        simpa [Real.dist_eq, abs_of_nonneg hnn] using hN m hm
      have hn_lt : ∫ z, |f z - χ n z| < ε / (2 * (M + 1)) := by
        have hnn : 0 ≤ ∫ z, |f z - χ n z| := integral_nonneg fun _ ↦ abs_nonneg _
        simpa [Real.dist_eq, abs_of_nonneg hnn] using hN n hn
      have hsub_eq : Λ (χ m) - Λ (χ n) = Λ (χ m - χ n) := by
        have h1 : (fun x ↦ χ m x - χ n x) + χ n = χ m := by ext z; simp
        have h_add := hΛ_add ((hχ_cd m).sub (hχ_cd n)) ((hχ_cs m).sub (hχ_cs n))
          (hχ_cd n) (hχ_cs n)
        rw [h1] at h_add
        change Λ (χ m) = Λ (χ m - χ n) + Λ (χ n) at h_add
        linarith
      have him : Integrable (fun z ↦ |f z - χ m z|) volume :=
        (hf.sub ((hχ_cd m).continuous.integrable_of_hasCompactSupport (hχ_cs m))).abs
      have hin : Integrable (fun z ↦ |f z - χ n z|) volume :=
        (hf.sub ((hχ_cd n).continuous.integrable_of_hasCompactSupport (hχ_cs n))).abs
      have himn : Integrable (fun z ↦ |(χ m - χ n) z|) volume :=
        (((hχ_cd m).continuous.sub (hχ_cd n).continuous).integrable_of_hasCompactSupport
          ((hχ_cs m).sub (hχ_cs n))).abs
      have htri : ∫ z, |(χ m - χ n) z| ≤ (∫ z, |f z - χ m z|) + ∫ z, |f z - χ n z| := by
        rw [← integral_add him hin]
        refine integral_mono himn (him.add hin) fun z ↦ ?_
        simp only [Pi.sub_apply]
        calc |χ m z - χ n z| = |(f z - χ n z) - (f z - χ m z)| := by ring_nf
          _ ≤ |f z - χ n z| + |f z - χ m z| := abs_sub _ _
          _ = |f z - χ m z| + |f z - χ n z| := add_comm _ _
      rw [Real.dist_eq, hsub_eq]
      have heq : ε / (2 * (M + 1)) + ε / (2 * (M + 1)) = ε / (M + 1) := by
        field_simp; ring
      have hlt' : (∫ z, |f z - χ m z|) + ∫ z, |f z - χ n z| < ε / (M + 1) := by
        linarith
      calc |Λ (χ m - χ n)| ≤ M * ∫ z, |(χ m - χ n) z| :=
            hΛ_bound ((hχ_cd m).sub (hχ_cd n)) ((hχ_cs m).sub (hχ_cs n))
        _ ≤ M * ((∫ z, |f z - χ m z|) + ∫ z, |f z - χ n z|) := by gcongr
        _ ≤ (M + 1) * ((∫ z, |f z - χ m z|) + ∫ z, |f z - χ n z|) := by
            gcongr; linarith
        _ < (M + 1) * (ε / (M + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ _ (by linarith)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have happrox_lim : Tendsto (fun n ↦ ∫ z, |f z - approx f hf n z|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (fun n ↦ (happrox_spec f hf n).2.2.le)
    have h_diff_zero : Tendsto (fun n ↦ Λ (χ n) - Λ (approx f hf n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendsto_atTop] at hχ_lim happrox_lim
      obtain ⟨N₁, hN₁⟩ := hχ_lim (ε / (2 * (M + 1))) (by positivity)
      obtain ⟨N₂, hN₂⟩ := happrox_lim (ε / (2 * (M + 1))) (by positivity)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : ∫ z, |f z - χ n z| < ε / (2 * (M + 1)) := by
        have hnn : 0 ≤ ∫ z, |f z - χ n z| := integral_nonneg fun _ ↦ abs_nonneg _
        simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₁ n (le_of_max_le_left hn)
      have h2 : ∫ z, |f z - approx f hf n z| < ε / (2 * (M + 1)) := by
        have hnn : 0 ≤ ∫ z, |f z - approx f hf n z| := integral_nonneg fun _ ↦ abs_nonneg _
        simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₂ n (le_of_max_le_right hn)
      have hsub_eq : Λ (χ n) - Λ (approx f hf n) = Λ (χ n - approx f hf n) := by
        have ha : (fun x ↦ χ n x - approx f hf n x) + approx f hf n = χ n := by ext z; simp
        have h_add := hΛ_add ((hχ_cd n).sub (happrox_spec f hf n).1)
          ((hχ_cs n).sub (happrox_spec f hf n).2.1)
          (happrox_spec f hf n).1 (happrox_spec f hf n).2.1
        rw [ha] at h_add
        change Λ (χ n) = Λ (χ n - approx f hf n) + Λ (approx f hf n) at h_add
        linarith
      have hi1 : Integrable (fun z ↦ |f z - χ n z|) volume :=
        (hf.sub ((hχ_cd n).continuous.integrable_of_hasCompactSupport (hχ_cs n))).abs
      have hi2 : Integrable (fun z ↦ |f z - approx f hf n z|) volume :=
        (hf.sub ((happrox_spec f hf n).1.continuous.integrable_of_hasCompactSupport
          (happrox_spec f hf n).2.1)).abs
      have hi12 : Integrable (fun z ↦ |(χ n - approx f hf n) z|) volume :=
        (((hχ_cd n).continuous.sub
          (happrox_spec f hf n).1.continuous).integrable_of_hasCompactSupport
          ((hχ_cs n).sub (happrox_spec f hf n).2.1)).abs
      have htri : ∫ z, |(χ n - approx f hf n) z| ≤
          (∫ z, |f z - χ n z|) + ∫ z, |f z - approx f hf n z| := by
        rw [← integral_add hi1 hi2]
        refine integral_mono hi12 (hi1.add hi2) fun z ↦ ?_
        simp only [Pi.sub_apply]
        calc |χ n z - approx f hf n z| = |(f z - approx f hf n z) - (f z - χ n z)| := by ring_nf
          _ ≤ |f z - approx f hf n z| + |f z - χ n z| := abs_sub _ _
          _ = |f z - χ n z| + |f z - approx f hf n z| := add_comm _ _
      rw [Real.dist_eq, sub_zero, hsub_eq]
      have heq : ε / (2 * (M + 1)) + ε / (2 * (M + 1)) = ε / (M + 1) := by
        field_simp; ring
      have hlt' : (∫ z, |f z - χ n z|) + ∫ z, |f z - approx f hf n z| < ε / (M + 1) := by
        linarith
      calc |Λ (χ n - approx f hf n)|
          ≤ M * ∫ z, |(χ n - approx f hf n) z| :=
            hΛ_bound ((hχ_cd n).sub (happrox_spec f hf n).1)
              ((hχ_cs n).sub (happrox_spec f hf n).2.1)
        _ ≤ M * ((∫ z, |f z - χ n z|) + ∫ z, |f z - approx f hf n z|) := by gcongr
        _ ≤ (M + 1) * ((∫ z, |f z - χ n z|) + ∫ z, |f z - approx f hf n z|) := by
            gcongr; linarith
        _ < (M + 1) * (ε / (M + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ _ (by linarith)
    have hL_approx : Tendsto (fun n ↦ Λ (approx f hf n)) atTop (𝓝 L) := by
      have heq : (fun n ↦ Λ (approx f hf n)) = fun n ↦ Λ (χ n) - (Λ (χ n) - Λ (approx f hf n)) :=
        funext fun n ↦ by ring
      rw [heq]
      simpa using hL.sub h_diff_zero
    have hlim_eq : Λbar f = L := by
      dsimp only [Λbar]
      split_ifs
      exact hL_approx.limUnder_eq
    rwa [hlim_eq]
  have hΛbar_eq : ∀ {χ : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → Λbar χ = Λ χ := by
    intro χ hχ hχc
    have hint : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχc
    have ht := hΛbar_tendsto hint (fun _ ↦ hχ) (fun _ ↦ hχc) (by simp)
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hΛbar_add : ∀ {f g : ℂ → ℝ}, Integrable f volume → Integrable g volume →
      Λbar (f + g) = Λbar f + Λbar g := by
    intro f g hf hg
    have h1 := hΛbar_tendsto hf (fun n ↦ (happrox_spec f hf n).1)
      (fun n ↦ (happrox_spec f hf n).2.1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (fun n ↦ (happrox_spec f hf n).2.2.le))
    have h2 := hΛbar_tendsto hg (fun n ↦ (happrox_spec g hg n).1)
      (fun n ↦ (happrox_spec g hg n).2.1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (fun n ↦ (happrox_spec g hg n).2.2.le))
    have h12_lim : Tendsto (fun n ↦ ∫ z, |(f + g) z - (approx f hf n + approx g hg n) z|)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
        (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      have hi1 := (hf.sub ((happrox_spec f hf n).1.continuous.integrable_of_hasCompactSupport
        (happrox_spec f hf n).2.1)).abs
      have hi2 := (hg.sub ((happrox_spec g hg n).1.continuous.integrable_of_hasCompactSupport
        (happrox_spec g hg n).2.1)).abs
      have hi12 := ((hf.add hg).sub
        (((happrox_spec f hf n).1.continuous.add
          (happrox_spec g hg n).1.continuous).integrable_of_hasCompactSupport
          ((happrox_spec f hf n).2.1.add (happrox_spec g hg n).2.1))).abs
      calc ∫ z, |(f + g) z - (approx f hf n + approx g hg n) z|
          ≤ ∫ z, (|f z - approx f hf n z| + |g z - approx g hg n z|) := by
            refine integral_mono hi12 (hi1.add hi2) fun z ↦ ?_
            simp only [Pi.add_apply]
            calc |f z + g z - (approx f hf n z + approx g hg n z)|
                = |(f z - approx f hf n z) + (g z - approx g hg n z)| := by ring_nf
              _ ≤ |f z - approx f hf n z| + |g z - approx g hg n z| := abs_add_le _ _
        _ = (∫ z, |f z - approx f hf n z|) + ∫ z, |g z - approx g hg n z| := integral_add hi1 hi2
        _ ≤ 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) :=
            add_le_add (happrox_spec f hf n).2.2.le (happrox_spec g hg n).2.2.le
        _ = 2 * (1 / (n + 1 : ℝ)) := by ring
    have h12 := hΛbar_tendsto (hf.add hg)
      (fun n ↦ (happrox_spec f hf n).1.add (happrox_spec g hg n).1)
      (fun n ↦ (happrox_spec f hf n).2.1.add (happrox_spec g hg n).2.1) h12_lim
    have h_sum_eq : (fun n ↦ Λ (fun x ↦ approx f hf n x + approx g hg n x)) =
        fun n ↦ Λ (approx f hf n) + Λ (approx g hg n) := funext fun n ↦
      hΛ_add (happrox_spec f hf n).1 (happrox_spec f hf n).2.1
        (happrox_spec g hg n).1 (happrox_spec g hg n).2.1
    rw [h_sum_eq] at h12
    exact tendsto_nhds_unique h12 (h1.add h2)
  have hΛbar_smul : ∀ (c : ℝ) {f : ℂ → ℝ}, Integrable f volume →
      Λbar (fun z ↦ c * f z) = c * Λbar f := by
    intro c f hf
    have h1 := hΛbar_tendsto hf (fun n ↦ (happrox_spec f hf n).1)
      (fun n ↦ (happrox_spec f hf n).2.1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (fun n ↦ (happrox_spec f hf n).2.2.le))
    have hc_lim : Tendsto (fun n ↦ ∫ z, |c * f z - c * approx f hf n z|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun n : ℕ ↦ |c| * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |c|)
        (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      have heq : (fun z ↦ |c * f z - c * approx f hf n z|) =
          fun z ↦ |c| * |f z - approx f hf n z| := funext fun z ↦ by
        rw [← mul_sub, abs_mul]
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (happrox_spec f hf n).2.2.le (abs_nonneg c)
    have hc := hΛbar_tendsto (hf.const_mul c)
      (fun n ↦ contDiff_const.mul (happrox_spec f hf n).1)
      (fun n ↦ (happrox_spec f hf n).2.1.mul_left) hc_lim
    have h_eq : (fun n ↦ Λ (fun z ↦ c * approx f hf n z)) =
        fun n ↦ c * Λ (approx f hf n) := funext fun n ↦
      hΛ_smul c (happrox_spec f hf n).1 (happrox_spec f hf n).2.1
    rw [h_eq] at hc
    exact tendsto_nhds_unique hc (h1.const_mul c)
  have hΛbar_bound : ∀ {f : ℂ → ℝ}, Integrable f volume → |Λbar f| ≤ M * ∫ z, |f z| := by
    intro f hf
    have h1 := hΛbar_tendsto hf (fun n ↦ (happrox_spec f hf n).1)
      (fun n ↦ (happrox_spec f hf n).2.1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (fun n ↦ (happrox_spec f hf n).2.2.le))
    have h2 : Tendsto (fun n ↦ M * ∫ z, |approx f hf n z|) atTop (𝓝 (M * ∫ z, |f z|)) := by
      refine Tendsto.const_mul M ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hi1 := hf.abs
      have hi2 := ((happrox_spec f hf n).1.continuous.integrable_of_hasCompactSupport
        (happrox_spec f hf n).2.1 (μ := volume)).abs
      have hid := (hf.sub ((happrox_spec f hf n).1.continuous.integrable_of_hasCompactSupport
        (happrox_spec f hf n).2.1 (μ := volume))).abs
      rw [Real.dist_eq, ← integral_sub hi2 hi1]
      have h_le : |∫ z, (|approx f hf n z| - |f z|)| ≤ ∫ z, |f z - approx f hf n z| := by
        calc |∫ z, (|approx f hf n z| - |f z|)|
            ≤ ∫ z, |(|approx f hf n z| - |f z|)| := abs_integral_le_integral_abs
          _ ≤ ∫ z, |f z - approx f hf n z| := by
              refine integral_mono (hi2.sub hi1).abs hid fun z ↦ ?_
              exact (abs_abs_sub_abs_le_abs_sub (approx f hf n z) (f z)).trans_eq
                (abs_sub_comm _ _)
      have hlt : 1 / ((n : ℝ) + 1) < ε := by
        have : (N : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (one_div_le_one_div_of_le (by positivity) this).trans_lt hN
      exact h_le.trans_lt ((happrox_spec f hf n).2.2.trans hlt)
    exact le_of_tendsto_of_tendsto h1.abs h2
      (Eventually.of_forall fun n ↦ hΛ_bound (happrox_spec f hf n).1 (happrox_spec f hf n).2.1)
  have hΛbar_pos_bounds : ∀ {f : ℂ → ℝ}, Integrable f volume → (∀ z, 0 ≤ f z) →
      m * (∫ z, f z) ≤ Λbar f ∧ Λbar f ≤ M * ∫ z, f z := by
    intro f hf hf0
    let χ : ℕ → ℂ → ℝ := fun n ↦
      Classical.choose (exists_smooth_compact_nonneg_L1_close hf hf0
        (by positivity : (0 : ℝ) < 1 / (n + 1)))
    have hχ_spec (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ n) ∧ HasCompactSupport (χ n) ∧
        (∀ z, 0 ≤ χ n z) ∧ ∫ z, |f z - χ n z| < 1 / (n + 1 : ℝ) :=
      Classical.choose_spec (exists_smooth_compact_nonneg_L1_close hf hf0
        (by positivity : (0 : ℝ) < 1 / (n + 1)))
    have hχ_lim : Tendsto (fun n ↦ ∫ z, |f z - χ n z|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (fun n ↦ (hχ_spec n).2.2.2.le)
    have h1 := hΛbar_tendsto hf (fun n ↦ (hχ_spec n).1) (fun n ↦ (hχ_spec n).2.1) hχ_lim
    have h2 : Tendsto (fun n ↦ ∫ z, χ n z) atTop (𝓝 (∫ z, f z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hi1 := hf
      have hi2 : Integrable (χ n) volume :=
        (hχ_spec n).1.continuous.integrable_of_hasCompactSupport (hχ_spec n).2.1
      rw [Real.dist_eq, ← integral_sub hi2 hi1]
      have h_le : |∫ z, (χ n z - f z)| ≤ ∫ z, |f z - χ n z| := by
        calc |∫ z, (χ n z - f z)| ≤ ∫ z, |χ n z - f z| := abs_integral_le_integral_abs
          _ = ∫ z, |f z - χ n z| := by congr 1; ext z; rw [abs_sub_comm]
      have hlt : 1 / ((n : ℝ) + 1) < ε := by
        have : (N : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (one_div_le_one_div_of_le (by positivity) this).trans_lt hN
      exact h_le.trans_lt ((hχ_spec n).2.2.2.trans hlt)
    exact ⟨le_of_tendsto_of_tendsto (h2.const_mul m) h1 (Eventually.of_forall fun n ↦
        (hΛ_pos_bounds (hχ_spec n).1 (hχ_spec n).2.1 (hχ_spec n).2.2.1).1),
      le_of_tendsto_of_tendsto h1 (h2.const_mul M) (Eventually.of_forall fun n ↦
        (hΛ_pos_bounds (hχ_spec n).1 (hχ_spec n).2.1 (hχ_spec n).2.2.1).2)⟩
  have hΛbar_mono : ∀ {f g : ℂ → ℝ}, Integrable f volume → Integrable g volume →
      (∀ z, f z ≤ g z) → Λbar f ≤ Λbar g := by
    intro f g hf hg hfg
    have hnn := hΛbar_pos_bounds (hg.sub hf) (fun z ↦ sub_nonneg.mpr (hfg z))
    have h0 : 0 ≤ m * ∫ z, (g - f) z :=
      mul_nonneg hφ.hm.le (integral_nonneg fun z ↦ sub_nonneg.mpr (hfg z))
    have hsub : Λbar (g - f) = Λbar g - Λbar f := by
      have hg_eq : g = (g - f) + f := by ext z; simp
      have ha := hΛbar_add (hg.sub hf) hf
      rw [← hg_eq] at ha; linarith
    linarith [hnn.1]
  have hΛbar_L1_tendsto : ∀ {ι : Type} {p : Filter ι} {F : ι → ℂ → ℝ} {f : ℂ → ℝ},
      (∀ i, Integrable (F i) volume) → Integrable f volume →
      Tendsto (fun i ↦ ∫ z, |F i z - f z|) p (𝓝 0) →
      Tendsto (fun i ↦ Λbar (F i)) p (𝓝 (Λbar f)) := by
    intro ι p F f hFi hf hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_mul : Tendsto (fun i ↦ M * ∫ z, |F i z - f z|) p (𝓝 0) := by
      simpa using hlim.const_mul M
    have h_abs : Tendsto (fun i ↦ |Λbar (F i) - Λbar f|) p (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) h_mul
      have hsub : Λbar (F i) - Λbar f = Λbar (F i - f) := by
        have hF : F i = (F i - f) + f := by ext z; simp
        have ha := hΛbar_add ((hFi i).sub hf) hf
        rw [← hF] at ha; linarith
      rw [hsub]
      exact hΛbar_bound ((hFi i).sub hf)
    filter_upwards [Metric.tendsto_nhds.mp h_abs ε hε] with i hi
    simpa [Real.dist_eq] using hi
  let μ₀ : ∀ E : Set ℂ, MeasurableSet E → ℝ≥0∞ := fun E _ ↦
    ⨆ n : ℕ, ENNReal.ofReal (Λbar ((E ∩ ball (0 : ℂ) n).indicator 1))
  have h_empty : μ₀ ∅ MeasurableSet.empty = 0 := by
    have hΛ0 : Λbar (fun _ ↦ (0 : ℝ)) = 0 := by
      simpa using hΛbar_smul 0 (integrable_zero ℂ ℝ volume)
    have h_n : ∀ n : ℕ, ENNReal.ofReal (Λbar ((∅ ∩ ball (0 : ℂ) n).indicator 1)) = 0 :=
      fun n ↦ by simp [hΛ0]
    simp only [μ₀, h_n, ciSup_const]
  have h_iUnion : ∀ ⦃f : ℕ → Set ℂ⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (fun i j ↦ Disjoint (f i) (f j)) →
      μ₀ (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, μ₀ (f i) (hf i) := by
    intro f hf hdisj
    dsimp only [μ₀]
    have h_fixed_n : ∀ n : ℕ,
        ENNReal.ofReal (Λbar (((⋃ i, f i) ∩ ball (0 : ℂ) n).indicator 1)) =
          ∑' i, ENNReal.ofReal (Λbar ((f i ∩ ball (0 : ℂ) n).indicator 1)) := by
      intro n
      let g : ℕ → ℂ → ℝ := fun i ↦ (f i ∩ ball (0 : ℂ) n).indicator 1
      let S : ℕ → ℂ → ℝ := fun N z ↦ ∑ i ∈ Finset.range N, g i z
      let F : ℂ → ℝ := ((⋃ i, f i) ∩ ball (0 : ℂ) n).indicator 1
      have hg_int : ∀ i, Integrable (g i) volume := fun i ↦
        (integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
          measure_ball_lt_top |>.ne)).integrable_indicator ((hf i).inter measurableSet_ball)
      have hS_int : ∀ N, Integrable (S N) volume := fun N ↦ by
        induction N with
        | zero => simp [S]
        | succ k ih =>
            have : S (k + 1) = S k + g k := by ext z; simp [S, Finset.sum_range_succ]
            rw [this]; exact ih.add (hg_int k)
      have hF_int : Integrable F volume :=
        (integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
          measure_ball_lt_top |>.ne)).integrable_indicator
          ((MeasurableSet.iUnion hf).inter measurableSet_ball)
      have h_pt : ∀ z, Tendsto (fun N ↦ |S N z - F z|) atTop (𝓝 0) := by
        intro z
        by_cases hz : z ∈ (⋃ i, f i) ∩ ball (0 : ℂ) n
        · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hz.1
          have h_ev : ∀ N ≥ i₀ + 1, S N z = 1 := fun N hN ↦ by
            have hi₀_mem : i₀ ∈ Finset.range N := Finset.mem_range.mpr (by omega)
            rw [show S N z = ∑ i ∈ Finset.range N, g i z from rfl,
              Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd hi₀_mem h)]
            · simp [g, hi₀, hz.2]
            · dsimp only [g]
              rw [indicator_of_notMem]
              intro hmem; exact (hdisj hi).le_bot ⟨hmem.1, hi₀⟩
          have hF1 : F z = 1 := indicator_of_mem hz _
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (i₀ + 1)] with N hN
          simp [h_ev N hN, hF1]
        · have hS0 : ∀ N, S N z = 0 := fun N ↦ by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            dsimp only [g]
            rw [indicator_of_notMem]
            intro hmem; exact hz ⟨mem_iUnion.mpr ⟨i, hmem.1⟩, hmem.2⟩
          have hF0 : F z = 0 := indicator_of_notMem hz _
          simp [S, hS0, hF0]
      have h_bound : ∀ N z, ‖|S N z - F z|‖ ≤ (ball (0 : ℂ) n).indicator (fun _ ↦ (1 : ℝ)) z := by
        intro N z
        have hS_le : 0 ≤ S N z ∧ S N z ≤ (ball (0 : ℂ) n).indicator (fun _ ↦ (1 : ℝ)) z := by
          constructor
          · exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z
          · by_cases hzb : z ∈ ball (0 : ℂ) n
            · rw [indicator_of_mem hzb]
              by_cases hex : ∃ i ∈ Finset.range N, z ∈ f i
              · obtain ⟨i₀, hi₀_mem, hi₀⟩ := hex
                rw [show S N z = ∑ i ∈ Finset.range N, g i z from rfl,
                  Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd hi₀_mem h)]
                · simp [g, hi₀, hzb]
                · dsimp only [g]
                  rw [indicator_of_notMem]; intro hm; exact (hdisj hi).le_bot ⟨hm.1, hi₀⟩
              · push Not at hex
                rw [show S N z = 0 from Finset.sum_eq_zero fun i hi ↦ by
                  dsimp only [g]
                  exact indicator_of_notMem (fun (hm : z ∈ f i ∩ ball (0 : ℂ) n) ↦ hex i hi hm.1) _]
                exact zero_le_one
            · rw [indicator_of_notMem hzb]
              exact le_of_eq (Finset.sum_eq_zero fun i _ ↦ by
                dsimp only [g]
                exact indicator_of_notMem (fun (hm : z ∈ f i ∩ ball (0 : ℂ) n) ↦ hzb hm.2) _)
        have hF_le : 0 ≤ F z ∧ F z ≤ (ball (0 : ℂ) n).indicator (fun _ ↦ (1 : ℝ)) z := by
          constructor
          · exact indicator_nonneg (fun _ _ ↦ zero_le_one) z
          · exact indicator_le_indicator_of_subset inter_subset_right zero_le_one z
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        constructor <;> linarith [hS_le.1, hS_le.2, hF_le.1, hF_le.2]
      have hb_int : Integrable ((ball (0 : ℂ) n).indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
      have h_L1 : Tendsto (fun N ↦ ∫ z, |S N z - F z|) atTop (𝓝 0) := by
        simpa using tendsto_integral_of_dominated_convergence _
          (fun N ↦ ((hS_int N).sub hF_int).abs.aestronglyMeasurable)
          hb_int (fun N ↦ ae_of_all _ (h_bound N)) (ae_of_all _ h_pt)
      have h_Λ_lim := hΛbar_L1_tendsto hS_int hF_int h_L1
      have h_Λ_sum : ∀ N, Λbar (S N) = ∑ i ∈ Finset.range N, Λbar (g i) := by
        intro N
        induction N with
        | zero =>
            have h0 : S 0 = fun _ ↦ (0 : ℝ) * 0 := by ext; simp [S]
            rw [Finset.sum_range_zero, h0]; simpa using hΛbar_smul 0 (integrable_zero ℂ ℝ volume)
        | succ k ih =>
            have hSk : S (k + 1) = S k + g k := by
              ext z; simp [S, Finset.sum_range_succ]
            rw [hSk, hΛbar_add (hS_int k) (hg_int k), ih, Finset.sum_range_succ]
      simp_rw [h_Λ_sum] at h_Λ_lim
      have hg_nn : ∀ i, 0 ≤ Λbar (g i) := fun i ↦
        (mul_nonneg hφ.hm.le (integral_nonneg fun z ↦
          indicator_nonneg (fun _ _ ↦ zero_le_one) z)).trans
          (hΛbar_pos_bounds (hg_int i) (fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z)).1
      have hsum : HasSum (fun i ↦ Λbar (g i)) (Λbar F) :=
        (hasSum_iff_tendsto_nat_of_nonneg hg_nn (Λbar F)).mpr h_Λ_lim
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hg_nn hsum.summable]
    have h_mono : ∀ i : ℕ, Monotone (fun n : ℕ ↦
        ENNReal.ofReal (Λbar ((f i ∩ ball (0 : ℂ) n).indicator 1))) := by
      intro i m n hmn
      apply ENNReal.ofReal_le_ofReal
      refine hΛbar_mono
        ((integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
          measure_ball_lt_top |>.ne)).integrable_indicator ((hf i).inter measurableSet_ball))
        ((integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
          measure_ball_lt_top |>.ne)).integrable_indicator ((hf i).inter measurableSet_ball))
        fun z ↦ indicator_le_indicator_of_subset
          (inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast hmn)))
          zero_le_one z
    simp_rw [h_fixed_n, ← lintegral_count]
    exact (lintegral_iSup (fun _ ↦ measurable_of_countable _) fun m n hmn i ↦ h_mono i hmn).symm
  let ν : Measure ℂ := Measure.ofMeasurable μ₀ h_empty h_iUnion
  have hν_ge : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ ν E := by
    intro E hE
    rw [Measure.ofMeasurable_apply E hE]
    have h_vol : volume E = ⨆ n : ℕ, volume (E ∩ ball (0 : ℂ) n) := by
      have hunion : E = ⋃ n : ℕ, E ∩ ball (0 : ℂ) n := by
        ext z
        simp only [mem_iUnion, mem_inter_iff, mem_ball, dist_zero_right]
        exact ⟨fun hz ↦ let ⟨n, hn⟩ := exists_nat_gt ‖z‖; ⟨n, hz, hn⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
      conv_lhs => rw [hunion]
      exact (Monotone.measure_iUnion fun a b hab ↦
        inter_subset_inter_right E (ball_subset_ball (by exact_mod_cast hab)))
    rw [h_vol, ENNReal.mul_iSup]
    refine iSup_mono fun n ↦ ?_
    have hint : Integrable ((E ∩ ball (0 : ℂ) n).indicator (1 : ℂ → ℝ)) volume :=
      (integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
        measure_ball_lt_top |>.ne)).integrable_indicator (hE.inter measurableSet_ball)
    have hbd := (hΛbar_pos_bounds hint (fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z)).1
    have hfin : volume (E ∩ ball (0 : ℂ) n) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hint_eq : ∫ z, (E ∩ ball (0 : ℂ) n).indicator (1 : ℂ → ℝ) z =
        (volume (E ∩ ball (0 : ℂ) n)).toReal := by
      simp [integral_indicator (hE.inter measurableSet_ball), Measure.real]
    rw [hint_eq] at hbd
    calc ENNReal.ofReal m * volume (E ∩ ball (0 : ℂ) n)
        = ENNReal.ofReal m * ENNReal.ofReal (volume (E ∩ ball (0 : ℂ) n)).toReal := by
          rw [ENNReal.ofReal_toReal hfin]
      _ = ENNReal.ofReal (m * (volume (E ∩ ball (0 : ℂ) n)).toReal) :=
          (ENNReal.ofReal_mul hφ.hm.le).symm
      _ ≤ ENNReal.ofReal (Λbar ((E ∩ ball (0 : ℂ) n).indicator 1)) := ENNReal.ofReal_le_ofReal hbd
  have hν_le : ∀ E : Set ℂ, MeasurableSet E → ν E ≤ ENNReal.ofReal M * volume E := by
    intro E hE
    rw [Measure.ofMeasurable_apply E hE]
    refine iSup_le fun n ↦ ?_
    have hint : Integrable ((E ∩ ball (0 : ℂ) n).indicator (1 : ℂ → ℝ)) volume :=
      (integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
        measure_ball_lt_top |>.ne)).integrable_indicator (hE.inter measurableSet_ball)
    have hbd := (hΛbar_pos_bounds hint (fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z)).2
    have hfin : volume (E ∩ ball (0 : ℂ) n) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hint_eq : ∫ z, (E ∩ ball (0 : ℂ) n).indicator (1 : ℂ → ℝ) z =
        (volume (E ∩ ball (0 : ℂ) n)).toReal := by
      simp [integral_indicator (hE.inter measurableSet_ball), Measure.real]
    rw [hint_eq] at hbd
    calc ENNReal.ofReal (Λbar ((E ∩ ball (0 : ℂ) n).indicator 1))
        ≤ ENNReal.ofReal (M * (volume (E ∩ ball (0 : ℂ) n)).toReal) := ENNReal.ofReal_le_ofReal hbd
      _ = ENNReal.ofReal M * ENNReal.ofReal (volume (E ∩ ball (0 : ℂ) n)).toReal :=
          ENNReal.ofReal_mul hM0
      _ = ENNReal.ofReal M * volume (E ∩ ball (0 : ℂ) n) := by rw [ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal M * volume E := by gcongr; exact inter_subset_left
  have hν_le_smul : ν ≤ ENNReal.ofReal M • volume :=
    Measure.le_iff.mpr fun E hE ↦ by rw [smul_apply, smul_eq_mul]; exact hν_le E hE
  have hν_loc : IsLocallyFiniteMeasure ν := by
    refine ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, ?_⟩⟩
    exact (hν_le _ measurableSet_ball).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hν_ind : ∀ {E : Set ℂ}, MeasurableSet E → volume E < ⊤ →
      (ν E).toReal = Λbar (E.indicator 1) := by
    intro E hE hEfin
    let g : ℕ → ℂ → ℝ := fun n ↦ (E ∩ ball (0 : ℂ) n).indicator 1
    have hg_int : ∀ n, Integrable (g n) volume := fun n ↦
      (integrableOn_const (hs := (measure_mono inter_subset_right).trans_lt
        measure_ball_lt_top |>.ne)).integrable_indicator (hE.inter measurableSet_ball)
    have hE_int : Integrable (E.indicator (1 : ℂ → ℝ)) volume :=
      (integrableOn_const (hs := hEfin.ne)).integrable_indicator hE
    have h_pt : ∀ z, Tendsto (fun n ↦ |g n z - E.indicator (1 : ℂ → ℝ) z|) atTop (𝓝 0) := by
      intro z
      by_cases hz : z ∈ E
      · obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hz_ball : z ∈ ball (0 : ℂ) n := by
          rw [mem_ball, dist_zero_right]
          exact hN.trans_le (by exact_mod_cast hn)
        simp [g, hz, hz_ball]
      · simp [g, hz]
    have h_bound : ∀ n z, ‖|g n z - E.indicator (1 : ℂ → ℝ) z|‖ ≤ E.indicator (1 : ℂ → ℝ) z := by
      intro n z
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
      have hg0 : 0 ≤ g n z := indicator_nonneg (fun _ _ ↦ zero_le_one) z
      have hg1 : g n z ≤ E.indicator (1 : ℂ → ℝ) z :=
        indicator_le_indicator_of_subset inter_subset_left zero_le_one z
      constructor <;> linarith
    have h_L1 : Tendsto (fun n ↦ ∫ z, |g n z - E.indicator (1 : ℂ → ℝ) z|) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence _
        (fun n ↦ ((hg_int n).sub hE_int).abs.aestronglyMeasurable)
        hE_int (fun n ↦ ae_of_all _ (h_bound n)) (ae_of_all _ h_pt)
    have h_lim := hΛbar_L1_tendsto hg_int hE_int h_L1
    have h_mono : Monotone (fun n : ℕ ↦ ENNReal.ofReal (Λbar (g n))) := fun a b hab ↦
      ENNReal.ofReal_le_ofReal (hΛbar_mono (hg_int a) (hg_int b) fun z ↦
        indicator_le_indicator_of_subset
          (inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast hab)))
          zero_le_one z)
    have h_enn : Tendsto (fun n ↦ ENNReal.ofReal (Λbar (g n))) atTop
        (𝓝 (ENNReal.ofReal (Λbar (E.indicator 1)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_lim
    have hνE : ν E = ENNReal.ofReal (Λbar (E.indicator 1)) := by
      rw [Measure.ofMeasurable_apply E hE]
      exact tendsto_nhds_unique (tendsto_atTop_iSup h_mono) h_enn
    have h_nn : 0 ≤ Λbar (E.indicator (1 : ℂ → ℝ)) :=
      (mul_nonneg hφ.hm.le (integral_nonneg fun z ↦
        indicator_nonneg (fun _ _ ↦ zero_le_one) z)).trans
        (hΛbar_pos_bounds hE_int (fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z)).1
    rw [hνE, ENNReal.toReal_ofReal h_nn]
  have h_int_eq : ∀ {f : ℂ → ℝ}, Integrable f volume → ∫ z, f z ∂ν = Λbar f := by
    intro f hf
    refine Integrable.induction (P := fun g ↦ ∫ z, g z ∂ν = Λbar g) ?_ ?_ ?_ ?_ hf
    · intro c s hs hsfin
      have h_int_s : Integrable (s.indicator (1 : ℂ → ℝ)) volume :=
        (integrableOn_const (hs := hsfin.ne)).integrable_indicator hs
      have h_eq : s.indicator (fun _ ↦ c) = fun z ↦ c * s.indicator (1 : ℂ → ℝ) z := by
        ext z; by_cases hz : z ∈ s <;> simp [hz]
      rw [h_eq, integral_const_mul, hΛbar_smul c h_int_s, ← hν_ind hs hsfin,
        integral_indicator hs]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, Measure.real, one_mul, mul_comm]
    · intro f₁ f₂ _ hf₁ hf₂ h1 h2
      have hf₁ν : Integrable f₁ ν :=
        (hf₁.smul_measure ENNReal.ofReal_ne_top).mono_measure hν_le_smul
      have hf₂ν : Integrable f₂ ν :=
        (hf₂.smul_measure ENNReal.ofReal_ne_top).mono_measure hν_le_smul
      calc ∫ z, (f₁ + f₂) z ∂ν = ∫ z, f₁ z + f₂ z ∂ν := rfl
        _ = ∫ z, f₁ z ∂ν + ∫ z, f₂ z ∂ν := integral_add hf₁ν hf₂ν
        _ = Λbar f₁ + Λbar f₂ := by rw [h1, h2]
        _ = Λbar (f₁ + f₂) := (hΛbar_add hf₁ hf₂).symm
    · let F₁ : (ℂ →₁[volume] ℝ) → ℝ := fun g ↦ ∫ z, g z ∂ν
      let F₂ : (ℂ →₁[volume] ℝ) → ℝ := fun g ↦ Λbar g
      have hF₁_cont : Continuous F₁ := by
        rw [Metric.continuous_iff]
        intro g ε hε
        refine ⟨ε / (M + 1), by positivity, fun {g'} hdist ↦ ?_⟩
        have hg_int : Integrable (g : ℂ → ℝ) volume := L1.integrable_coeFn g
        have hg'_int : Integrable (g' : ℂ → ℝ) volume := L1.integrable_coeFn g'
        have hg_ν : Integrable (g : ℂ → ℝ) ν :=
          (hg_int.smul_measure ENNReal.ofReal_ne_top).mono_measure hν_le_smul
        have hg'_ν : Integrable (g' : ℂ → ℝ) ν :=
          (hg'_int.smul_measure ENNReal.ofReal_ne_top).mono_measure hν_le_smul
        rw [Real.dist_eq, ← integral_sub hg'_ν hg_ν]
        have h_le : ENNReal.ofReal |∫ z, (g' z - g z) ∂ν| ≤ ENNReal.ofReal (M * dist g' g) := by
          have hmeas : AEStronglyMeasurable (fun z ↦ g' z - g z) volume :=
            (hg'_int.sub hg_int).aestronglyMeasurable
          calc ENNReal.ofReal |∫ z, (g' z - g z) ∂ν|
              ≤ ENNReal.ofReal (∫ z, |g' z - g z| ∂ν) :=
                ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
            _ = ∫⁻ z, ENNReal.ofReal |g' z - g z| ∂ν :=
                ofReal_integral_eq_lintegral_ofReal (hg'_ν.sub hg_ν).abs
                  (ae_of_all _ fun _ ↦ abs_nonneg _)
            _ ≤ ∫⁻ z, ENNReal.ofReal |g' z - g z| ∂(ENNReal.ofReal M • volume) :=
                lintegral_mono' hν_le_smul le_rfl
            _ = ENNReal.ofReal M * ∫⁻ z, ‖g' z - g z‖ₑ := by
                rw [lintegral_smul_measure, smul_eq_mul]
                congr 1; refine lintegral_congr fun z ↦ (Real.eNorm_eq_ofReal_abs _).symm
            _ = ENNReal.ofReal M * eLpNorm (fun z ↦ g' z - g z) 1 volume := by
                rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
            _ = ENNReal.ofReal M * ENNReal.ofReal (dist g' g) := by
                congr 1
                rw [dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
                refine eLpNorm_congr_ae ?_
                filter_upwards [Lp.coeFn_sub g' g] with z hz
                exact hz.symm
            _ = ENNReal.ofReal (M * dist g' g) := (ENNReal.ofReal_mul hM0).symm
        have h_ab := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 dist_nonneg)).mp h_le
        calc |∫ z, (g' z - g z) ∂ν| ≤ M * dist g' g := h_ab
          _ ≤ (M + 1) * dist g' g := by gcongr; linarith
          _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
          _ = ε := mul_div_cancel₀ _ (by linarith)
      have hF₂_cont : Continuous F₂ := by
        rw [Metric.continuous_iff]
        intro g ε hε
        refine ⟨ε / (M + 1), by positivity, fun {g'} hdist ↦ ?_⟩
        have hg_int : Integrable (g : ℂ → ℝ) volume := L1.integrable_coeFn g
        have hg'_int : Integrable (g' : ℂ → ℝ) volume := L1.integrable_coeFn g'
        have hg_sub_int : Integrable (⇑(g' - g)) volume := L1.integrable_coeFn (g' - g)
        have hsub : Λbar g' - Λbar g = Λbar (⇑(g' - g)) := by
          have hg'_ae : (g' : ℂ → ℝ) =ᵐ[volume] ⇑(g' - g) + ⇑g := by
            filter_upwards [Lp.coeFn_sub g' g] with z hz
            change g' z = (g' - g) z + g z
            rw [Pi.sub_apply] at hz
            linarith
          have h0 : ∫ z, |((g' : ℂ → ℝ) - (⇑(g' - g) + ⇑g)) z| = 0 := by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hg'_ae] with z hz
            simp [hz]
          have h_eq' : Λbar g' = Λbar (⇑(g' - g) + ⇑g) := by
            have hsub' : Λbar g' - Λbar (⇑(g' - g) + ⇑g) =
                Λbar ((g' : ℂ → ℝ) - (⇑(g' - g) + ⇑g)) := by
              have hg' : (g' : ℂ → ℝ) =
                  ((g' : ℂ → ℝ) - (⇑(g' - g) + ⇑g)) + (⇑(g' - g) + ⇑g) := by ext z; simp
              have ha := hΛbar_add (hg'_int.sub (hg_sub_int.add hg_int)) (hg_sub_int.add hg_int)
              rw [← hg'] at ha; linarith
            have hb := hΛbar_bound (hg'_int.sub (hg_sub_int.add hg_int))
            rw [h0, mul_zero, abs_nonpos_iff] at hb
            linarith
          have h_add_eq := hΛbar_add hg_sub_int hg_int
          linarith
        have h_le := hΛbar_bound hg_sub_int
        have h_dist_eq : ∫ z, |(g' - g) z| = dist g' g := by
          have h_en : ENNReal.ofReal (∫ z, |(g' - g) z|) = ENNReal.ofReal (dist g' g) := by
            calc ENNReal.ofReal (∫ z, |(g' - g) z|)
                = ∫⁻ z, ENNReal.ofReal |(g' - g) z| :=
                  ofReal_integral_eq_lintegral_ofReal hg_sub_int.abs
                    (ae_of_all _ fun _ ↦ abs_nonneg _)
              _ = ∫⁻ z, ‖(g' - g) z‖ₑ := by
                  refine lintegral_congr fun z ↦ (Real.eNorm_eq_ofReal_abs _).symm
              _ = eLpNorm (⇑(g' - g)) 1 volume :=
                  (eLpNorm_one_eq_lintegral_eNorm hg_sub_int.aestronglyMeasurable).symm
              _ = ENNReal.ofReal (dist g' g) := by
                  rw [dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
          exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _) dist_nonneg).mp
            h_en
        rw [Real.dist_eq, show F₂ g' - F₂ g = Λbar g' - Λbar g from rfl, hsub]
        calc |Λbar (⇑(g' - g))| ≤ M * ∫ z, |(g' - g) z| := h_le
          _ = M * dist g' g := by rw [h_dist_eq]
          _ ≤ (M + 1) * dist g' g := by gcongr; linarith
          _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
          _ = ε := mul_div_cancel₀ _ (by linarith)
      exact isClosed_eq hF₁_cont hF₂_cont
    · intro f₁ f₂ hae hf₁ h1
      have hae_ν : f₁ =ᵐ[ν] f₂ := (Measure.absolutelyContinuous_of_le_smul hν_le_smul).ae_eq hae
      have hf₂ : Integrable f₂ volume := hf₁.congr hae
      have h_sub : Λbar f₂ - Λbar f₁ = Λbar (f₂ - f₁) := by
        have hf2 : f₂ = (f₂ - f₁) + f₁ := by ext z; simp
        have ha := hΛbar_add (hf₂.sub hf₁) hf₁
        rw [← hf2] at ha; linarith
      have h0 : ∫ z, |(f₂ - f₁) z| = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with z hz
        simp [hz]
      have h_eq : |Λbar f₂ - Λbar f₁| ≤ 0 := by
        rw [h_sub]; exact (hΛbar_bound (hf₂.sub hf₁)).trans (by rw [h0, mul_zero])
      rw [← integral_congr_ae hae_ν, h1]
      linarith [abs_nonpos_iff.mp h_eq]
  refine ⟨ν, ⟨⟨hψ_cont, hν_loc, ?_⟩, hφ.hm, hφ.hmM, hν_ge, hν_le⟩⟩
  intro χ hχ hχc
  have hχ_int : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχc
  rw [h_int_eq hχ_int, hΛbar_eq hχ hχc]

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
