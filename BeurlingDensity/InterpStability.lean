import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary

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

/-! ### Common weighted-space and Gaussian helpers -/

private lemma mem_interpConst_set_of_lt {φ : ℂ → ℝ} {p : ℝ≥0∞} {Γ : Set ℂ} {M₀ : ℝ≥0∞}
    (h : interpConst φ p Γ < M₀) (a : ℂ → ℂ) (ha : seqNorm φ p Γ a < ∞) :
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ γ ∈ Γ, f γ = a γ) ∧ fockNorm φ p f ≤ M₀ * seqNorm φ p Γ a := by
  unfold interpConst at h
  obtain ⟨M₁, hM₁, hM₁_lt⟩ := sInf_lt_iff.mp h
  obtain ⟨f, hf, hfa, hfn⟩ := hM₁ a ha
  exact ⟨f, hf, hfa, hfn.trans (mul_le_mul_of_nonneg_right hM₁_lt.le zero_le)⟩

private lemma fockNorm_add_le (φ : ℂ → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ℂ → ℂ) :
    fockNorm φ p (f + g) ≤ fockNorm φ p f + fockNorm φ p g := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [fockNorm, ↓reduceIte]
    refine iSup_le fun z ↦ ?_
    calc ENNReal.ofReal (‖(f + g) z‖ * Real.exp (-φ z))
        ≤ ENNReal.ofReal ((‖f z‖ + ‖g z‖) * Real.exp (-φ z)) := by
          gcongr; exact norm_add_le _ _
      _ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) + ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) := by
          rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ (⨆ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) +
            (⨆ w, ENNReal.ofReal (‖g w‖ * Real.exp (-φ w))) :=
          add_le_add (le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) z)
            (le_iSup (fun w ↦ ENNReal.ofReal (‖g w‖ * Real.exp (-φ w))) z)
  · simp only [fockNorm, ite_eq_right hp']
    have heq : (fun z ↦ (f + g) z * (Real.exp (-φ z) : ℂ)) =
        (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) + (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) := by
      ext z; simp [add_mul]
    rw [heq]
    exact eLpNorm_add_le hp

private lemma fockNorm_smul (φ : ℂ → ℝ) (p : ℝ≥0∞) (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ p (c • f) = ENNReal.ofReal ‖c‖ * fockNorm φ p f := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [fockNorm, ↓reduceIte, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc,
      ENNReal.ofReal_mul (norm_nonneg c), ENNReal.mul_iSup]
  · simp only [fockNorm, ite_eq_right hp']
    have heq : (fun z ↦ (c • f) z * (Real.exp (-φ z) : ℂ)) =
        c • (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) := by
      ext z; simp [mul_assoc]
    rw [heq, eLpNorm_const_smul]
    congr 1
    simp [eNorm_eq_nnNorm, ENNReal.ofReal]

private lemma seqNorm_apply_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
    (a : ℂ → ℂ) {γ : ℂ} (hγ : γ ∈ Γ) :
    ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ≤ seqNorm φ p Γ a := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [seqNorm, ↓reduceIte]
    exact le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))) γ hγ
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    simp only [seqNorm, ite_eq_right hp']
    have hle : ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal ≤
        ∑' x : Γ, ENNReal.ofReal (‖a x‖ * Real.exp (-φ x)) ^ p.toReal :=
      le_tsum (f := fun x : Γ ↦ ENNReal.ofReal (‖a x‖ * Real.exp (-φ x)) ^ p.toReal) ⟨γ, hγ⟩
    have hpow := ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hq.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow

private lemma seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ' Γ : Set ℂ}
    (hsub : Γ' ⊆ Γ) (a : ℂ → ℂ) : seqNorm φ p Γ' a ≤ seqNorm φ p Γ a := by
  by_cases hp' : p = ∞
  · subst hp'
    simp only [seqNorm, ↓reduceIte]
    exact iSup₂_le fun γ hγ ↦
      le_iSup₂ (f := fun γ _ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ))) γ (hsub hγ)
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    simp only [seqNorm, ite_eq_right hp']
    exact ENNReal.rpow_le_rpow
      (tsum_mono_subtype (fun γ ↦ ENNReal.ofReal (‖a γ‖ * Real.exp (-φ γ)) ^ p.toReal) hsub)
      (by positivity)

private lemma lintegral_mul_rpow_le_of_one_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A B : α → ℝ≥0∞} (hA : AEMeasurable A ν) (hB : AEMeasurable B ν) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, A x * B x ∂ν) ^ q ≤ (∫⁻ x, A x ∂ν) ^ (q - 1) * ∫⁻ x, A x * B x ^ q ∂ν := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  · have hconj : Real.HolderConjugate q.conjExponent q :=
      (Real.HolderConjugate.conjExponent hq1).symm
    set q' := q.conjExponent
    have hq'0 : 0 < q' := hconj.pos
    have hfac : ∀ x, A x * B x = A x ^ (1 / q') * (A x ^ (1 / q) * B x) := fun x ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      simp_rw [one_div]; rw [hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
      (f := fun x ↦ A x ^ (1 / q')) (g := fun x ↦ A x ^ (1 / q) * B x)
      (hA.pow_const _) ((hA.pow_const _).mul hB)
    have hL1 : (∫⁻ x, (A x ^ (1 / q')) ^ q' ∂ν) ^ (1 / q') = (∫⁻ x, A x ∂ν) ^ (1 / q') := by
      congr 1; exact lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.ne_zero, ENNReal.rpow_one]
    have hL2 : (∫⁻ x, (A x ^ (1 / q) * B x) ^ q ∂ν) ^ (1 / q) =
        (∫⁻ x, A x * B x ^ q ∂ν) ^ (1 / q) := by
      congr 1; exact lintegral_congr fun x ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    simp_rw [hfac]; rw [hL1, hL2] at hhold
    have hr := ENNReal.rpow_le_rpow hhold hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hr
    have hq'_mul : 1 / q' * q = q - 1 := by
      have hinv := hconj.inv_add_inv_eq_one
      have h1 : 1 / q' = 1 - 1 / q := by simp only [one_div]; linarith
      rw [h1, sub_mul, one_mul, one_div_mul_cancel hq0.ne']
    rwa [hq'_mul] at hr

private lemma lintegral_exp_neg_mul_normSq (a : ℝ) (ha : 0 < a) (γ : ℂ) :
    ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-a * ‖z - γ‖ ^ 2)) = ENNReal.ofReal (Real.pi / a) := by
  have hpolar := BOC.lintegral_comp_normSq_sub γ (F := fun t ↦ ENNReal.ofReal (Real.exp (-a * t)))
    (by fun_prop)
  rw [hpolar]
  have hsup : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t)) =
      ⨆ n : ℕ, ∫⁻ t in Ioo (0 : ℝ) n, ENNReal.ofReal (Real.exp (-a * t)) := by
    let gI : ℕ → ℝ → ℝ≥0∞ := fun n ↦
      (Ioo (0 : ℝ) n).indicator fun t ↦ ENNReal.ofReal (Real.exp (-a * t))
    rw [← lintegral_indicator measurableSet_Ioi]
    have hpt : ∀ t, (Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-a * s))) t =
        ⨆ n : ℕ, gI n t := fun t ↦ by
      by_cases ht : 0 < t
      · obtain ⟨n, hn⟩ := exists_nat_gt t
        exact le_antisymm (le_iSup_of_le n (by simp [gI, ht, hn]))
          (iSup_le fun k ↦ by by_cases hk : t ∈ Ioo (0 : ℝ) k <;> simp [gI, ht, hk])
      · simp [gI, ht]
    rw [lintegral_congr hpt, lintegral_iSup']
    · exact iSup_congr fun n ↦
        lintegral_indicator measurableSet_Ioo (fun t ↦ ENNReal.ofReal (Real.exp (-a * t)))
    · exact fun n ↦ (ENNReal.continuous_ofReal.measurable.comp
        (by fun_prop)).indicator measurableSet_Ioo |>.aemeasurable
    · exact ae_of_all _ fun t n m hnm ↦ by
        by_cases hn : t ∈ Ioo (0 : ℝ) n
        · have hm : t ∈ Ioo (0 : ℝ) m := ⟨hn.1, hn.2.trans_le (Nat.cast_le.mpr hnm)⟩
          simp [gI, hn, hm]
        · simp [gI, hn]
  have hint_eq : ∀ n : ℕ, ∫⁻ t in Ioo (0 : ℝ) n, ENNReal.ofReal (Real.exp (-a * t)) =
      ENNReal.ofReal ((1 - Real.exp (-a * n)) / a) := fun n ↦ by
    have hc : Continuous (fun t : ℝ ↦ Real.exp (-a * t)) :=
      (continuous_const.mul continuous_id).rexp
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(1 / a) * Real.exp (-a * s))
        (Real.exp (-a * t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      convert (h1.exp).const_mul (-(1 / a)) using 1
      field_simp [ha.ne']
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hc.intervalIntegrable _ _)]
    congr 1; simp only [mul_zero, Real.exp_zero]; field_simp [ha.ne']; ring
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-a * n)) / a))
      atTop (𝓝 (ENNReal.ofReal (1 / a))) := by
    have ht1 : Tendsto (fun n : ℕ ↦ Real.exp (-a * n)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ a * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop ha
      have hfun : (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) =
          (fun x : ℝ ↦ Real.exp (-x)) ∘ (fun n : ℕ ↦ a * (n : ℝ)) := by
        ext n; simp [neg_mul]
      rw [hfun]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    have ht2 : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-a * n)) / a) atTop (𝓝 (1 / a)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht1).div_const a
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht2
  have hmono : Monotone fun n : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-a * n)) / a) := fun m n hmn ↦
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hmn])) 1)
      ha.le)
  have hsup_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t)) =
      ENNReal.ofReal (1 / a) := by
    rw [hsup]; simp_rw [hint_eq]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim
  rw [hsup_eq, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1; ring

/-! ### Lemma 5: Linear interpolation on `φ + ε|z|²` -/

private lemma gaussian_tsum_le {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (z : ℂ) :
    ∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal (8 * Real.exp (η ^ 2 / 4) / (η ^ 2 * α)) := by
  set c_vol : ℝ := Real.pi * (η / 2) ^ 2
  have hc_vol : 0 < c_vol := by positivity
  have hc_ne0 : ENNReal.ofReal c_vol ≠ 0 := (ENNReal.ofReal_pos.mpr hc_vol).ne'
  have hc_top : ENNReal.ofReal c_vol ≠ ∞ := ENNReal.ofReal_ne_top
  have hF_meas : Measurable (fun w : ℂ ↦ ENNReal.ofReal (Real.exp (-(α / 2) * ‖w - z‖ ^ 2))) := by
    fun_prop
  have hmul : ENNReal.ofReal c_vol *
      ∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (η ^ 2 / 4)) * ENNReal.ofReal (Real.pi / (α / 2)) := by
    rw [← ENNReal.tsum_mul_left]
    calc ∑' γ : Γ, ENNReal.ofReal c_vol * ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2))
        = ∑' γ : Γ, ∫⁻ _w in ball (γ : ℂ) (η / 2),
            ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2)) := by
          refine tsum_congr fun γ ↦ ?_
          rw [setLIntegral_const, BOC.volume_ball_complex _ (half_pos hη).le, mul_comm]
      _ ≤ ∑' γ : Γ, ∫⁻ w in ball (γ : ℂ) (η / 2),
            ENNReal.ofReal (Real.exp (η ^ 2 / 4)) *
              ENNReal.ofReal (Real.exp (-(α / 2) * ‖w - z‖ ^ 2)) := by
          refine tsum_le_tsum fun γ ↦ setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hdw : ‖w - (γ : ℂ)‖ ≤ η / 2 := (mem_ball_iff_norm.mp hw).le
          have htri : ‖w - z‖ ≤ ‖z - (γ : ℂ)‖ + ‖w - (γ : ℂ)‖ := by
            have := dist_triangle z (γ : ℂ) w
            simpa only [dist_eq_norm, norm_sub_rev z w, norm_sub_rev (γ : ℂ) w] using this
          have hsq : ‖w - z‖ ^ 2 ≤ 2 * ‖z - (γ : ℂ)‖ ^ 2 + 2 * (η / 2) ^ 2 := by
            have h1 : (‖z - (γ : ℂ)‖ + ‖w - (γ : ℂ)‖) ^ 2 ≤
                2 * ‖z - (γ : ℂ)‖ ^ 2 + 2 * ‖w - (γ : ℂ)‖ ^ 2 := by
              nlinarith [sq_nonneg (‖z - (γ : ℂ)‖ - ‖w - (γ : ℂ)‖)]
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
              pow_le_pow_left₀ (norm_nonneg _) hdw 2]
          nlinarith [sq_nonneg η]
      _ = ENNReal.ofReal (Real.exp (η ^ 2 / 4)) *
            ∑' γ : Γ, ∫⁻ w in ball (γ : ℂ) (η / 2),
              ENNReal.ofReal (Real.exp (-(α / 2) * ‖w - z‖ ^ 2)) := by
          simp_rw [lintegral_const_mul _ hF_meas]
          rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (Real.exp (η ^ 2 / 4)) *
            ∫⁻ w, ENNReal.ofReal (Real.exp (-(α / 2) * ‖w - z‖ ^ 2)) := by
          gcongr
          exact BOC.tsum_lintegral_ball_le_of_sep hη hsep _ hF_meas
      _ = ENNReal.ofReal (Real.exp (η ^ 2 / 4)) * ENNReal.ofReal (Real.pi / (α / 2)) := by
          rw [lintegral_exp_neg_mul_normSq (α / 2) (by positivity) z]
  calc ∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2))
      = (ENNReal.ofReal c_vol)⁻¹ *
          (ENNReal.ofReal c_vol * ∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_top, one_mul]
    _ ≤ (ENNReal.ofReal c_vol)⁻¹ *
          (ENNReal.ofReal (Real.exp (η ^ 2 / 4)) * ENNReal.ofReal (Real.pi / (α / 2))) := by
        gcongr
    _ = ENNReal.ofReal (8 * Real.exp (η ^ 2 / 4) / (η ^ 2 * α)) := by
        rw [← ENNReal.ofReal_inv_of_pos hc_vol, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [c_vol]
        field_simp [Real.pi_pos.ne', hη.ne', hα.ne']
        ring

private lemma gaussian_summable {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (z : ℂ) :
    Summable (fun γ : Γ ↦ Real.exp (-α * ‖z - γ‖ ^ 2)) := by
  have hne : (∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2))) ≠ ∞ :=
    ((gaussian_tsum_le hη hsep hα hα1 z).trans_lt ENNReal.ofReal_lt_top).ne
  exact (ENNReal.summable_toReal hne).congr fun γ ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le

private lemma quad_weight_identity (φ : ℂ → ℝ) (ε : ℝ) (γ z : ℂ) :
    (φ z - φ γ) + (2 * ε * (conj γ * z).re - 2 * ε * ‖γ‖ ^ 2) -
      (φ z + ε * ‖z‖ ^ 2) + (φ γ + ε * ‖γ‖ ^ 2) = -ε * ‖z - γ‖ ^ 2 := by
  have hnorm : ‖z - γ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj γ * z).re + ‖γ‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re,
      conj_re, conj_im, neg_mul, sub_neg_eq_add]
    ring
  rw [hnorm]
  ring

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
  have hlag_ex : ∀ γ : Γ, ∃ f : ℂ → ℂ, MemFock φ p f ∧ f γ = 1 ∧
      (∀ γ' ∈ Γ, γ' ≠ (γ : ℂ) → f γ' = 0) ∧
      fockNorm φ p f ≤ ENNReal.ofReal (M₀ * Real.exp (-φ γ)) := by
    intro γ
    let d : ℂ → ℂ := fun z ↦ if z = (γ : ℂ) then 1 else 0
    have hd_norm : seqNorm φ p Γ d = ENNReal.ofReal (Real.exp (-φ γ)) := by
      by_cases hp' : p = ∞
      · subst hp'
        simp only [seqNorm, ↓reduceIte]
        refine le_antisymm (iSup₂_le fun γ' _ ↦ ?_) ?_
        · by_cases hγ' : γ' = (γ : ℂ)
          · simp [d, hγ']
          · simp [d, hγ']
        · exact (by simp [d] : ENNReal.ofReal (Real.exp (-φ γ)) ≤
            ENNReal.ofReal (‖d γ‖ * Real.exp (-φ γ))).trans
            (le_iSup₂ (f := fun γ' _ ↦ ENNReal.ofReal (‖d γ'‖ * Real.exp (-φ γ'))) γ.1 γ.2)
      · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
        rw [seqNorm, ite_eq_right hp']
        have htsum : (∑' γ' : Γ, ENNReal.ofReal (‖d γ'‖ * Real.exp (-φ γ')) ^ p.toReal) =
            ENNReal.ofReal (Real.exp (-φ γ)) ^ p.toReal := by
          rw [tsum_eq_single γ]
          · simp [d]
          · intro γ' hγ'
            have hne : (γ' : ℂ) ≠ (γ : ℂ) := fun h ↦ hγ' (Subtype.ext h)
            simp [d, hne, ENNReal.zero_rpow_of_pos hq]
        rw [htsum, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    obtain ⟨f, hf, hfd, hf_norm⟩ :=
      mem_interpConst_set_of_lt hI_lt_M₀ d (hd_norm ▸ ENNReal.ofReal_lt_top)
    refine ⟨f, hf, by simpa [d] using hfd γ.1 γ.2,
      fun γ' hγ' hne ↦ by simpa [d, hne] using hfd γ' hγ', ?_⟩
    rw [ENNReal.ofReal_mul hM₀_pos.le, ← hd_norm]
    exact hf_norm
  choose f_lag hf_lag hf_lag_one hf_lag_zero hf_lag_norm using hlag_ex
  have hM_pos : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨C₁, hC₁, hpt⟩ := lemma1_pointwise M hM_pos
  have hlag_pt : ∀ (γ : Γ) (z : ℂ), ‖f_lag γ z‖ ≤ C₁ * M₀ * Real.exp (φ z - φ γ) := by
    intro γ z
    have h1 := (hpt φ μ m hφ p hp (f_lag γ) (hf_lag γ) z).trans
      (mul_le_mul_of_nonneg_left (hf_lag_norm γ) zero_le)
    rw [← ENNReal.ofReal_mul hC₁.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (φ z)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    calc ‖f_lag γ z‖ ≤ C₁ * (M₀ * Real.exp (-φ γ)) * Real.exp (φ z) := hmul
      _ = C₁ * M₀ * Real.exp (φ z - φ γ) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  set C₂ : ℝ := 8 * Real.exp (η ^ 2 / 4) / η ^ 2
  set K_real : ℝ := C₁ * M₀ * max C₂ Real.pi
  have hK_real : 0 < K_real := by positivity
  set K : ℝ≥0 := Real.toNNReal K_real
  have hK_pos : 0 < K := Real.lt_toNNReal_iff_coe_lt.mpr hK_real
  refine ⟨K, hK_pos, fun p' hp' ε hε hε1 ↦ ?_⟩
  set ψ : ℂ → ℝ := fun z ↦ φ z + ε * ‖z‖ ^ 2
  let T : (ℂ → ℂ) → Γ → ℂ → ℂ := fun b γ z ↦
    b γ * f_lag γ z *
      Complex.exp (((2 * ε : ℝ) : ℂ) * (conj (γ : ℂ) * z - ((‖(γ : ℂ)‖ ^ 2 : ℝ) : ℂ)))
  let L : (ℂ → ℂ) → (ℂ → ℂ) := fun b z ↦ ∑' γ : Γ, T b γ z
  have hT_diff : ∀ b γ, Differentiable ℂ (T b γ) := fun b γ ↦
    ((hf_lag γ).1.const_mul (b γ)).mul
      ((((differentiable_id.const_mul (conj (γ : ℂ))).sub_const _).const_mul _).cexp)
  have hT_bd : ∀ (b : ℂ → ℂ) (γ : Γ) (z : ℂ),
      ‖T b γ z‖ * Real.exp (-ψ z) ≤
        C₁ * M₀ * (‖b γ‖ * Real.exp (-ψ γ)) * Real.exp (-ε * ‖z - γ‖ ^ 2) := by
    intro b γ z
    have hexp_norm :
        ‖Complex.exp (((2 * ε : ℝ) : ℂ) * (conj (γ : ℂ) * z - ((‖(γ : ℂ)‖ ^ 2 : ℝ) : ℂ)))‖ =
          Real.exp (2 * ε * (conj (γ : ℂ) * z).re - 2 * ε * ‖(γ : ℂ)‖ ^ 2) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re]
      ring
    rw [norm_mul, norm_mul, hexp_norm]
    have h1 := mul_le_mul_of_nonneg_left (hlag_pt γ z) (norm_nonneg (b γ))
    have h2 := mul_le_mul_of_nonneg_right h1
      (Real.exp_pos (2 * ε * (conj (γ : ℂ) * z).re - 2 * ε * ‖(γ : ℂ)‖ ^ 2)).le
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-ψ z)).le
    refine h3.trans_eq ?_
    have hexp_eq : Real.exp (φ z - φ γ) *
        Real.exp (2 * ε * (conj (γ : ℂ) * z).re - 2 * ε * ‖(γ : ℂ)‖ ^ 2) * Real.exp (-ψ z) =
        Real.exp (-ψ γ) * Real.exp (-ε * ‖z - γ‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [ψ]
      linarith [quad_weight_identity φ ε γ z]
    calc ‖b γ‖ * (C₁ * M₀ * Real.exp (φ z - φ γ)) *
          Real.exp (2 * ε * (conj (γ : ℂ) * z).re - 2 * ε * ‖(γ : ℂ)‖ ^ 2) * Real.exp (-ψ z)
        = C₁ * M₀ * ‖b γ‖ * (Real.exp (φ z - φ γ) *
            Real.exp (2 * ε * (conj (γ : ℂ) * z).re - 2 * ε * ‖(γ : ℂ)‖ ^ 2) *
            Real.exp (-ψ z)) := by ring
      _ = C₁ * M₀ * (‖b γ‖ * Real.exp (-ψ γ)) * Real.exp (-ε * ‖z - γ‖ ^ 2) := by
          rw [hexp_eq]; ring
  have hsumm_norm : ∀ b, seqNorm ψ p' Γ b < ∞ → ∀ z : ℂ, Summable (fun γ : Γ ↦ ‖T b γ z‖) := by
    intro b hb z
    have hB_le : ∀ γ : Γ, ‖b γ‖ * Real.exp (-ψ γ) ≤ (seqNorm ψ p' Γ b).toReal := fun γ ↦ by
      have h1 := ENNReal.toReal_mono hb.ne (seqNorm_apply_le hp' b γ.2)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_)
      ((gaussian_summable hη hsep hε hε1 z).mul_left
        (C₁ * M₀ * (seqNorm ψ p' Γ b).toReal * Real.exp (ψ z)))
    have hmul := mul_le_mul_of_nonneg_right (hT_bd b γ z) (Real.exp_pos (ψ z)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    refine hmul.trans ?_
    have hle : C₁ * M₀ * (‖b γ‖ * Real.exp (-ψ γ)) * Real.exp (-ε * ‖z - γ‖ ^ 2) *
        Real.exp (ψ z) ≤ C₁ * M₀ * (seqNorm ψ p' Γ b).toReal * Real.exp (ψ z) *
        Real.exp (-ε * ‖z - γ‖ ^ 2) := by
      have := hB_le γ
      calc C₁ * M₀ * (‖b γ‖ * Real.exp (-ψ γ)) * Real.exp (-ε * ‖z - γ‖ ^ 2) * Real.exp (ψ z)
          ≤ C₁ * M₀ * (seqNorm ψ p' Γ b).toReal * Real.exp (-ε * ‖z - γ‖ ^ 2) *
              Real.exp (ψ z) := by gcongr
        _ = C₁ * M₀ * (seqNorm ψ p' Γ b).toReal * Real.exp (ψ z) *
              Real.exp (-ε * ‖z - γ‖ ^ 2) := by ring
    exact hle
  have hsumm : ∀ b, seqNorm ψ p' Γ b < ∞ → ∀ z : ℂ, Summable (fun γ : Γ ↦ T b γ z) :=
    fun b hb z ↦ (hsumm_norm b hb z).of_norm
  have hL_diff : ∀ b, seqNorm ψ p' Γ b < ∞ → Differentiable ℂ (L b) := by
    intro b hb
    rw [← differentiableOn_univ]
    refine differentiableOn_univ.mpr fun z ↦ ?_
    set R : ℝ := ‖z‖ + 1
    have hψ_cont : Continuous ψ :=
      hφ.subharmonic.continuous.add (continuous_const.mul (continuous_norm.pow 2))
    obtain ⟨A_R, hA_R⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hψ_cont.continuousOn
    have hB_le : ∀ γ : Γ, ‖b γ‖ * Real.exp (-ψ γ) ≤ (seqNorm ψ p' Γ b).toReal := fun γ ↦ by
      have h1 := ENNReal.toReal_mono hb.ne (seqNorm_apply_le hp' b γ.2)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    let u : Γ → ℝ := fun γ ↦
      C₁ * M₀ * Real.exp (A_R + ε * R ^ 2) * (seqNorm ψ p' Γ b).toReal *
        Real.exp (-(ε / 2) * ‖(0 : ℂ) - γ‖ ^ 2)
    have hu : Summable u :=
      (gaussian_summable hη hsep (half_pos hε) (by linarith) 0).mul_left _
    have hdiff_ball : DifferentiableOn ℂ (L b) (ball 0 R) := by
      refine differentiableOn_tsum_of_summable_norm hu
        (fun γ ↦ (hT_diff b γ).differentiableOn) isOpen_ball fun γ w hw ↦ ?_
      have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
      have hψw : ψ w ≤ A_R := (le_abs_self _).trans (hA_R w (mem_closedBall_zero_iff.mpr hwR))
      have hsq : ‖(γ : ℂ)‖ ^ 2 ≤ 2 * ‖w - (γ : ℂ)‖ ^ 2 + 2 * R ^ 2 := by
        have htri : ‖(γ : ℂ)‖ ≤ ‖w - (γ : ℂ)‖ + ‖w‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (γ : ℂ) w 0
        have h1 : (‖w - (γ : ℂ)‖ + ‖w‖) ^ 2 ≤ 2 * ‖w - (γ : ℂ)‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
          nlinarith [sq_nonneg (‖w - (γ : ℂ)‖ - ‖w‖)]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
          pow_le_pow_left₀ (norm_nonneg _) hwR 2]
      have hmul := mul_le_mul_of_nonneg_right (hT_bd b γ w) (Real.exp_pos (ψ w)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      refine hmul.trans ?_
      have hexp_le : Real.exp (-ε * ‖w - (γ : ℂ)‖ ^ 2) * Real.exp (ψ w) ≤
          Real.exp (A_R + ε * R ^ 2) * Real.exp (-(ε / 2) * ‖(0 : ℂ) - γ‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, zero_sub, norm_neg]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc C₁ * M₀ * (‖b γ‖ * Real.exp (-ψ γ)) * Real.exp (-ε * ‖w - γ‖ ^ 2) * Real.exp (ψ w)
          ≤ C₁ * M₀ * (seqNorm ψ p' Γ b).toReal *
              (Real.exp (-ε * ‖w - (γ : ℂ)‖ ^ 2) * Real.exp (ψ w)) := by
            have := hB_le γ
            calc C₁ * M₀ * (‖b γ‖ * Real.exp (-ψ γ)) * Real.exp (-ε * ‖w - γ‖ ^ 2) *
                  Real.exp (ψ w)
                = C₁ * M₀ * (‖b γ‖ * Real.exp (-ψ γ)) *
                    (Real.exp (-ε * ‖w - γ‖ ^ 2) * Real.exp (ψ w)) := by ring
              _ ≤ C₁ * M₀ * (seqNorm ψ p' Γ b).toReal *
                    (Real.exp (-ε * ‖w - γ‖ ^ 2) * Real.exp (ψ w)) := by gcongr
        _ ≤ C₁ * M₀ * (seqNorm ψ p' Γ b).toReal *
              (Real.exp (A_R + ε * R ^ 2) * Real.exp (-(ε / 2) * ‖(0 : ℂ) - γ‖ ^ 2)) := by
            gcongr
        _ = u γ := by dsimp [u]; ring
    exact hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
  have hK_coe : ((K * (Real.toNNReal ε)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (K_real / ε) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ hK_real.le, Real.coe_toNNReal _ hε.le, div_eq_mul_inv]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    ext z
    refine tsum_congr fun γ ↦ ?_
    dsimp [T]; rw [hab γ.1 γ.2]
  · intro a b ha hb z
    dsimp [L]
    have heq : (fun γ : Γ ↦ T (a + b) γ z) = fun γ : Γ ↦ T a γ z + T b γ z := by
      ext γ; simp only [T, Pi.add_apply]; ring
    rw [heq, (hsumm a ha z).tsum_add (hsumm b hb z)]
  · intro c a _ha z
    dsimp [L]
    have heq : (fun γ : Γ ↦ T (c • a) γ z) = fun γ : Γ ↦ c * T a γ z := by
      ext γ; simp only [T, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, tsum_mul_left]
  · intro b hb
    have hdiff := hL_diff b hb
    have hinterp : ∀ γ₀ ∈ Γ, L b γ₀ = b γ₀ := by
      intro γ₀ hγ₀
      dsimp [L]
      rw [tsum_eq_single ⟨γ₀, hγ₀⟩]
      · simp only [T, hf_lag_one ⟨γ₀, hγ₀⟩, mul_one, Complex.ofReal_pow]
        rw [Complex.conj_mul', sub_self, mul_zero, Complex.exp_zero, mul_one]
      · intro γ hγ
        have hne : γ₀ ≠ (γ : ℂ) := fun h ↦ hγ (Subtype.ext h.symm)
        simp [T, hf_lag_zero γ γ₀ hγ₀ hne]
    have hpt_L : ∀ z : ℂ, ENNReal.ofReal (‖L b z‖ * Real.exp (-ψ z)) ≤
        ENNReal.ofReal (C₁ * M₀) *
          ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
            ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := by
      intro z
      have hsumm_w : Summable (fun γ : Γ ↦ ‖T b γ z‖ * Real.exp (-ψ z)) :=
        (hsumm_norm b hb z).mul_right _
      have hle : ‖L b z‖ * Real.exp (-ψ z) ≤ ∑' γ : Γ, ‖T b γ z‖ * Real.exp (-ψ z) := by
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hsumm_norm b hb z))
          (Real.exp_pos _).le
      calc ENNReal.ofReal (‖L b z‖ * Real.exp (-ψ z))
          ≤ ENNReal.ofReal (∑' γ : Γ, ‖T b γ z‖ * Real.exp (-ψ z)) := ENNReal.ofReal_le_ofReal hle
        _ = ∑' γ : Γ, ENNReal.ofReal (‖T b γ z‖ * Real.exp (-ψ z)) :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_w
        _ ≤ ∑' γ : Γ, ENNReal.ofReal (C₁ * M₀) *
              (ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
                ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) := by
            refine tsum_le_tsum fun γ ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal ((hT_bd b γ z).trans_eq (by ring))
        _ = ENNReal.ofReal (C₁ * M₀) *
              ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
                ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := ENNReal.tsum_mul_left
    have hnorm : fockNorm ψ p' (L b) ≤ (K * (Real.toNNReal ε)⁻¹ : ℝ≥0) * seqNorm ψ p' Γ b := by
      rw [hK_coe]
      by_cases hp'_inf : p' = ∞
      · subst hp'_inf
        simp only [fockNorm, ↓reduceIte]
        refine iSup_le fun z ↦ (hpt_L z).trans ?_
        have h1 : ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
            ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) ≤
            seqNorm ψ ∞ Γ b * ∑' γ : Γ, ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_le_tsum fun γ ↦
            mul_le_mul_of_nonneg_right (seqNorm_apply_le hp' b γ.2) zero_le
        calc ENNReal.ofReal (C₁ * M₀) *
              ∑' γ : Γ, ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ)) *
                ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))
            ≤ ENNReal.ofReal (C₁ * M₀) *
                (seqNorm ψ ∞ Γ b * ENNReal.ofReal (C₂ / ε)) := by
              gcongr
              refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
              simpa [C₂, mul_comm, mul_assoc, div_eq_mul_inv] using
                gaussian_tsum_le hη hsep hε hε1 z
          _ = ENNReal.ofReal (C₁ * M₀ * (C₂ / ε)) * seqNorm ψ ∞ Γ b := by
              rw [mul_comm (seqNorm ψ ∞ Γ b), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (K_real / ε) * seqNorm ψ ∞ Γ b := by
              gcongr
              dsimp [K_real]
              calc C₁ * M₀ * (C₂ / ε) = C₁ * M₀ * C₂ / ε := by ring
                _ ≤ C₁ * M₀ * max C₂ Real.pi / ε := by gcongr; exact le_max_left _ _
      · have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp').ne'
        set r : ℝ := p'.toReal
        have hr : 1 ≤ r := ENNReal.toReal_mono hp'_inf hp'
        have hr0 : 0 < r := by linarith
        have hψ_cont : Continuous ψ :=
          hφ.subharmonic.continuous.add (continuous_const.mul (continuous_norm.pow 2))
        have hL_meas : AEStronglyMeasurable (fun z ↦ L b z * (Real.exp (-ψ z) : ℂ)) volume :=
          (hdiff.continuous.mul
            (Complex.continuous_ofReal.comp hψ_cont.neg.rexp)).aestronglyMeasurable
        have : Countable Γ := (BOC.IsSeparated.countable ⟨η, hη, hsep⟩).to_subtype
        let B : Γ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (‖b γ‖ * Real.exp (-ψ γ))
        let Kε : ℂ → Γ → ℝ≥0∞ := fun z γ ↦ ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))
        have hpt_r : ∀ z : ℂ, ‖L b z * (Real.exp (-ψ z) : ℂ)‖ₑ ^ r ≤
            ENNReal.ofReal (C₁ * M₀) ^ r * ENNReal.ofReal (C₂ / ε) ^ (r - 1) *
              ∑' γ : Γ, B γ ^ r * Kε z γ := fun z ↦ by
          have hnorm_eq : ‖L b z * (Real.exp (-ψ z) : ℂ)‖ₑ =
              ENNReal.ofReal (‖L b z‖ * Real.exp (-ψ z)) := by
            rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [hnorm_eq]
          have h1 := ENNReal.rpow_le_rpow (hpt_L z) hr0.le
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le] at h1
          have hhold : (∑' γ : Γ, B γ * Kε z γ) ^ r ≤
              (∑' γ : Γ, Kε z γ) ^ (r - 1) * ∑' γ : Γ, B γ ^ r * Kε z γ := by
            have h := lintegral_mul_rpow_le_of_one_le (ν := Measure.count)
              (measurable_of_countable (Kε z)).aemeasurable
              (measurable_of_countable B).aemeasurable hr
            simp_rw [lintegral_count] at h
            refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
            · congr 2; ext γ; exact mul_comm _ _
            · congr 2; ext γ; exact mul_comm _ _
          have hKε_sum : ∑' γ : Γ, Kε z γ ≤ ENNReal.ofReal (C₂ / ε) := by
            simpa [Kε, C₂, mul_comm, mul_assoc, div_eq_mul_inv] using
              gaussian_tsum_le hη hsep hε hε1 z
          calc ENNReal.ofReal (‖L b z‖ * Real.exp (-ψ z)) ^ r
              ≤ ENNReal.ofReal (C₁ * M₀) ^ r * (∑' γ : Γ, B γ * Kε z γ) ^ r := h1
            _ ≤ ENNReal.ofReal (C₁ * M₀) ^ r *
                  ((∑' γ : Γ, Kε z γ) ^ (r - 1) * ∑' γ : Γ, B γ ^ r * Kε z γ) := by
                gcongr
            _ ≤ ENNReal.ofReal (C₁ * M₀) ^ r *
                  (ENNReal.ofReal (C₂ / ε) ^ (r - 1) * ∑' γ : Γ, B γ ^ r * Kε z γ) := by
                gcongr
            _ = ENNReal.ofReal (C₁ * M₀) ^ r * ENNReal.ofReal (C₂ / ε) ^ (r - 1) *
                  ∑' γ : Γ, B γ ^ r * Kε z γ := by ring
        have hKε_meas : ∀ γ : Γ, Measurable fun z : ℂ ↦ B γ ^ r * Kε z γ := fun γ ↦
          measurable_const.mul (by fun_prop)
        have hcoeff_ne_top :
            ENNReal.ofReal (C₁ * M₀) ^ r * ENNReal.ofReal (C₂ / ε) ^ (r - 1) ≠ ∞ :=
          ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
            (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr) ENNReal.ofReal_ne_top)
        have hint_pow : ∫⁻ z, ‖L b z * (Real.exp (-ψ z) : ℂ)‖ₑ ^ r ≤
            ENNReal.ofReal (K_real / ε) ^ r * ∑' γ : Γ, B γ ^ r := by
          calc ∫⁻ z, ‖L b z * (Real.exp (-ψ z) : ℂ)‖ₑ ^ r
              ≤ ∫⁻ z, ENNReal.ofReal (C₁ * M₀) ^ r * ENNReal.ofReal (C₂ / ε) ^ (r - 1) *
                  ∑' γ : Γ, B γ ^ r * Kε z γ := lintegral_mono hpt_r
            _ = ENNReal.ofReal (C₁ * M₀) ^ r * ENNReal.ofReal (C₂ / ε) ^ (r - 1) *
                  ∑' γ : Γ, ∫⁻ z, B γ ^ r * Kε z γ := by
                rw [lintegral_const_mul' _ _ hcoeff_ne_top,
                  lintegral_tsum fun γ ↦ (hKε_meas γ).aemeasurable]
            _ = ENNReal.ofReal (C₁ * M₀) ^ r * ENNReal.ofReal (C₂ / ε) ^ (r - 1) *
                  (ENNReal.ofReal (Real.pi / ε) * ∑' γ : Γ, B γ ^ r) := by
                congr 1
                have hinner : ∀ γ : Γ, ∫⁻ z, B γ ^ r * Kε z γ =
                    B γ ^ r * ENNReal.ofReal (Real.pi / ε) := fun γ ↦ by
                  rw [lintegral_const_mul _ (by fun_prop),
                    lintegral_exp_neg_mul_normSq ε hε γ.1]
                simp_rw [hinner, ENNReal.tsum_mul_right, mul_comm (∑' γ : Γ, B γ ^ r)]
            _ ≤ ENNReal.ofReal (C₁ * M₀) ^ r * ENNReal.ofReal (max C₂ Real.pi / ε) ^ (r - 1) *
                  (ENNReal.ofReal (max C₂ Real.pi / ε) * ∑' γ : Γ, B γ ^ r) := by
                gcongr
                · exact le_max_left _ _
                · exact le_max_right _ _
            _ = ENNReal.ofReal (K_real / ε) ^ r * ∑' γ : Γ, B γ ^ r := by
                have hpow_r : ENNReal.ofReal (max C₂ Real.pi / ε) ^ (r - 1) *
                    ENNReal.ofReal (max C₂ Real.pi / ε) =
                    ENNReal.ofReal (max C₂ Real.pi / ε) ^ r := by
                  nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal (max C₂ Real.pi / ε))]
                  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hr) zero_le_one,
                    sub_add_cancel]
                rw [mul_assoc (ENNReal.ofReal (C₁ * M₀) ^ r),
                  ← mul_assoc (ENNReal.ofReal (max C₂ Real.pi / ε) ^ (r - 1)), hpow_r,
                  ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 2; dsimp [K_real]; ring_nf
        have hpow_root := ENNReal.rpow_le_rpow hint_pow (one_div_nonneg.mpr hr0.le)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one] at hpow_root
        simpa only [fockNorm, hp'_inf, ↓reduceIte, seqNorm, B,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_inf hL_meas] using hpow_root
    exact ⟨⟨hdiff, hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hb)⟩, hinterp, hnorm⟩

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
  obtain ⟨C_loc, hC_loc, hpert⟩ := exists_local_complex_perturbation M hM_pos
  have hlap_abs : ∀ z, |paperLap ψ z| ≤ M := fun z ↦
    abs_le.mpr ⟨by linarith [(hψ_lap z).1, hφ.hm, hM_pos], (hψ_lap z).2⟩
  have hloc_ex : ∀ γ : Γ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball (γ : ℂ) 2) ∧ h γ = 0 ∧
      (∀ w ∈ ball (γ : ℂ) 2, |ψ w - ψ γ - (h w).re| ≤ 96 * M) ∧
      (∀ (p' : ℝ≥0∞), 1 ≤ p' → ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball (γ : ℂ) 2) →
        ∀ w ∈ ball (γ : ℂ) (1 / 2),
          ENNReal.ofReal (‖f w - f γ * Complex.exp (h w)‖ * Real.exp (-ψ w)) ≤
            ENNReal.ofReal (C_loc * dist w γ) *
              (if p' = ∞ then ⨆ ζ ∈ ball (γ : ℂ) 2, ENNReal.ofReal (‖f ζ‖ * Real.exp (-ψ ζ))
               else eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p'
                 (volume.restrict (ball (γ : ℂ) 2)))) :=
    fun γ ↦ hpert ψ (hψ_cd.of_le (by norm_num)) hlap_abs γ
  choose hloc _hh_diff _hh_zero hh_re hh_bd using hloc_ex
  set N_ov : ℕ := ⌊(2 * 2 / η + 1) ^ 2⌋₊
  set N_ov' : ℝ := max (N_ov : ℝ) 1
  have hN_ov'_ge1 : 1 ≤ N_ov' := le_max_right _ _
  set C₃ : ℝ := C_loc * N_ov'
  have hC₃ : 0 < C₃ := by positivity
  set δ : ℝ := min (1 / 2) (min (η / 4) (1 / (2 * C₃ * M₀ * Real.exp (96 * M))))
  have hδ : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eta : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_contr : C₃ * M₀ * Real.exp (96 * M) * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * C₃ * M₀ * Real.exp (96 * M)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc C₃ * M₀ * Real.exp (96 * M) * δ
        ≤ C₃ * M₀ * Real.exp (96 * M) * (1 / (2 * C₃ * M₀ * Real.exp (96 * M))) := by gcongr
      _ = 1 / 2 := by field_simp
  set C_ψ : ℝ := 2 * M₀ * Real.exp (96 * M)
  set C : ℝ≥0 := Real.toNNReal (Real.exp (2 * M) * C_ψ)
  have hC_pos : 0 < C := Real.lt_toNNReal_iff_coe_lt.mpr (by positivity)
  refine ⟨δ, C, hδ, hC_pos, fun e he ↦ ?_⟩
  have he_inj : Function.Injective e := by
    intro γ₁ γ₂ heq
    by_contra hne
    have hne' : (γ₁ : ℂ) ≠ (γ₂ : ℂ) := fun h ↦ hne (Subtype.ext h)
    have h1 := hsep γ₁.1 γ₁.2 γ₂.1 γ₂.2 hne'
    have h2 : dist (γ₁ : ℂ) (γ₂ : ℂ) ≤ dist (e γ₁) (γ₁ : ℂ) + dist (e γ₂) (γ₂ : ℂ) := by
      calc dist (γ₁ : ℂ) (γ₂ : ℂ) ≤ dist (γ₁ : ℂ) (e γ₁) + dist (e γ₁) (γ₂ : ℂ) :=
            dist_triangle _ _ _
        _ = dist (e γ₁) (γ₁ : ℂ) + dist (e γ₂) (γ₂ : ℂ) := by rw [heq, dist_comm (γ₁ : ℂ)]
    linarith [he γ₁, he γ₂]
  refine ⟨he_inj, ?_⟩
  let e_eq : Γ ≃ Set.range e := Equiv.ofBijective
    (fun γ ↦ ⟨e γ, Set.mem_range_self γ⟩)
    ⟨fun _ _ h ↦ he_inj (congrArg Subtype.val h), fun ⟨_, γ, rfl⟩ ↦ ⟨γ, rfl⟩⟩
  have hseq_range : ∀ u : ℂ → ℂ, seqNorm ψ p (Set.range e) u =
      if p = ∞ then ⨆ γ : Γ, ENNReal.ofReal (‖u (e γ)‖ * Real.exp (-ψ (e γ)))
      else (∑' γ : Γ, ENNReal.ofReal (‖u (e γ)‖ * Real.exp (-ψ (e γ))) ^ p.toReal) ^
        (1 / p.toReal) := by
    intro u
    by_cases hp' : p = ∞
    · simp only [seqNorm, hp', ↓reduceIte, iSup_range]
    · simp only [seqNorm, hp', ↓reduceIte]
      congr 1
      exact (e_eq.tsum_eq
        (fun w : Set.range e ↦ ENNReal.ofReal (‖u w‖ * Real.exp (-ψ w)) ^ p.toReal)).symm
  have hE_bd : ∀ f : ℂ → ℂ, MemFock ψ p f →
      (if p = ∞ then ⨆ γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (hloc γ (e γ))‖ *
          Real.exp (-ψ (e γ)))
       else (∑' γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (hloc γ (e γ))‖ *
          Real.exp (-ψ (e γ))) ^ p.toReal) ^ (1 / p.toReal)) ≤
        ENNReal.ofReal (C₃ * δ) * fockNorm ψ p f := by
    intro f hf
    by_cases hp' : p = ∞
    · simp only [hp', ↓reduceIte, fockNorm]
      refine iSup_le fun γ ↦ ?_
      have hw : e γ ∈ ball (γ : ℂ) (1 / 2) := mem_ball.mpr ((he γ).trans_le hδ_half)
      have h1 := hh_bd γ ∞ le_top f hf.1.differentiableOn (e γ) hw
      simp only [↓reduceIte] at h1
      refine h1.trans (mul_le_mul ?_ (iSup₂_le fun ζ _ ↦
        le_iSup (fun u ↦ ENNReal.ofReal (‖f u‖ * Real.exp (-ψ u))) ζ) zero_le zero_le)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_mul_of_one_le_right hC_loc.le hN_ov'_ge1)
        (he γ).le dist_nonneg (by positivity))
    · simp only [hp', ↓reduceIte, fockNorm]
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      set r : ℝ := p.toReal
      have hr : 1 ≤ r := ENNReal.toReal_mono hp' hp
      have hr0 : 0 < r := by linarith
      have : Countable Γ := (BOC.IsSeparated.countable ⟨η, hη, hsep⟩).to_subtype
      let F : ℂ → ℝ≥0∞ := fun ζ ↦ ‖f ζ * (Real.exp (-ψ ζ) : ℂ)‖ₑ ^ r
      have hf_cont : Continuous fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ) :=
        hf.1.continuous.mul (Complex.continuous_ofReal.comp hψ_cd.continuous.neg.rexp)
      have hF_meas : Measurable F :=
        (continuous_eNorm.comp hf_cont).measurable.pow_const r
      have hterm : ∀ γ : Γ,
          ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (hloc γ (e γ))‖ *
            Real.exp (-ψ (e γ))) ^ r ≤
          ENNReal.ofReal (C_loc * δ) ^ r * ∫⁻ ζ in ball (γ : ℂ) 2, F ζ := fun γ ↦ by
        have hw : e γ ∈ ball (γ : ℂ) (1 / 2) := mem_ball.mpr ((he γ).trans_le hδ_half)
        have h1 := hh_bd γ p hp f hf.1.differentiableOn (e γ) hw
        simp only [hp', ↓reduceIte] at h1
        have h2 := ENNReal.rpow_le_rpow (h1.trans (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (he γ).le hC_loc.le)) zero_le))
          hr0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le] at h2
        refine h2.trans_eq ?_
        congr 1
        have hmeas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ))
            (volume.restrict (ball (γ : ℂ) 2)) :=
          hf_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hmeas, one_div, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]
      have hsum : ∑' γ : Γ,
          ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (hloc γ (e γ))‖ *
            Real.exp (-ψ (e γ))) ^ r ≤
          ENNReal.ofReal (C_loc * δ) ^ r * (ENNReal.ofReal N_ov' *
            eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p volume ^ r) := by
        calc ∑' γ : Γ, ENNReal.ofReal (‖f (e γ) - f γ * Complex.exp (hloc γ (e γ))‖ *
              Real.exp (-ψ (e γ))) ^ r
            ≤ ∑' γ : Γ, ENNReal.ofReal (C_loc * δ) ^ r * ∫⁻ ζ in ball (γ : ℂ) 2, F ζ :=
              tsum_le_tsum hterm
          _ = ENNReal.ofReal (C_loc * δ) ^ r * ∑' γ : Γ, ∫⁻ ζ in ball (γ : ℂ) 2, F ζ :=
              ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal (C_loc * δ) ^ r * ((N_ov : ℝ≥0∞) * ∫⁻ ζ, F ζ) := by
              gcongr
              exact BOC.tsum_lintegral_ball_le_of_card_le
                (fun z t ht ↦ BOC.card_le_floor_of_sep hη hsep t ht) F hF_meas
          _ ≤ ENNReal.ofReal (C_loc * δ) ^ r * (ENNReal.ofReal N_ov' *
                eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p volume ^ r) := by
              gcongr
              · rw [← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
              · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf_cont.aestronglyMeasurable,
                  one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]
      have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hr0.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne',
        ENNReal.rpow_one, ENNReal.rpow_one] at hpow
      refine hpow.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hN_pow : N_ov' ^ (1 / r) ≤ N_ov' :=
        (Real.rpow_le_rpow_of_exponent_le hN_ov'_ge1
          (div_le_one_of_le₀ hr hr0.le)).trans_eq (Real.rpow_one _)
      calc C_loc * δ * N_ov' ^ (1 / r) ≤ C_loc * δ * N_ov' := by gcongr
        _ = C₃ * δ := by dsimp [C₃]; ring
  have hstep : ∀ a' : ℂ → ℂ, seqNorm ψ p (Set.range e) a' < ∞ →
      ∃ f : ℂ → ℂ, MemFock ψ p f ∧
        fockNorm ψ p f ≤ ENNReal.ofReal (M₀ * Real.exp (96 * M)) * seqNorm ψ p (Set.range e) a' ∧
        seqNorm ψ p (Set.range e) (a' - f) ≤
          ENNReal.ofReal (1 / 2) * seqNorm ψ p (Set.range e) a' := by
    intro a' ha'
    let a : ℂ → ℂ := fun z ↦
      if hz : z ∈ Γ then a' (e ⟨z, hz⟩) * Complex.exp (-hloc ⟨z, hz⟩ (e ⟨z, hz⟩)) else 0
    have ha_le : seqNorm ψ p Γ a ≤
        ENNReal.ofReal (Real.exp (96 * M)) * seqNorm ψ p (Set.range e) a' := by
      have hpt_γ : ∀ γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-ψ γ)) ≤
          ENNReal.ofReal (Real.exp (96 * M)) *
            ENNReal.ofReal (‖a' (e γ)‖ * Real.exp (-ψ (e γ))) := fun γ ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmem2 : e γ ∈ ball (γ : ℂ) 2 := mem_ball.mpr ((he γ).trans (by linarith))
        have hre := (abs_le.mp (hh_re γ (e γ) hmem2)).2
        have haγ : a γ = a' (e γ) * Complex.exp (-hloc γ (e γ)) := by simp [a, γ.2]
        rw [haγ, norm_mul, Complex.norm_exp, neg_re, mul_assoc, ← Real.exp_add]
        calc ‖a' (e γ)‖ * Real.exp (-(hloc γ (e γ)).re + -ψ γ)
            ≤ ‖a' (e γ)‖ * Real.exp (96 * M + -ψ (e γ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hre])) (norm_nonneg _)
          _ = Real.exp (96 * M) * (‖a' (e γ)‖ * Real.exp (-ψ (e γ))) := by
              rw [Real.exp_add]; ring
      rw [hseq_range a']
      by_cases hp' : p = ∞
      · simp only [seqNorm, hp', ↓reduceIte, ENNReal.mul_iSup]
        exact iSup₂_le fun γ hγ ↦ le_iSup_of_le ⟨γ, hγ⟩ (hpt_γ ⟨γ, hγ⟩)
      · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
        simp only [seqNorm, hp', ↓reduceIte]
        have hsum : ∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-ψ γ)) ^ p.toReal ≤
            ENNReal.ofReal (Real.exp (96 * M)) ^ p.toReal *
              ∑' γ : Γ, ENNReal.ofReal (‖a' (e γ)‖ * Real.exp (-ψ (e γ))) ^ p.toReal := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun γ ↦ ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          exact ENNReal.rpow_le_rpow (hpt_γ γ) hq.le
        have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)
        rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow
    have ha_fin : seqNorm ψ p Γ a < ∞ :=
      ha_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha')
    obtain ⟨f, hf, hfa, hf_norm⟩ := mem_interpConst_set_of_lt hI_lt_M₀ a ha_fin
    have hf_le : fockNorm ψ p f ≤
        ENNReal.ofReal (M₀ * Real.exp (96 * M)) * seqNorm ψ p (Set.range e) a' := by
      refine hf_norm.trans ?_
      rw [ENNReal.ofReal_mul hM₀_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left ha_le zero_le
    have hres : seqNorm ψ p (Set.range e) (a' - f) ≤
        ENNReal.ofReal (1 / 2) * seqNorm ψ p (Set.range e) a' := by
      have heq_res : ∀ γ : Γ, ‖(a' - f) (e γ)‖ =
          ‖f (e γ) - f γ * Complex.exp (hloc γ (e γ))‖ := fun γ ↦ by
        have h1 : f γ = a' (e γ) * Complex.exp (-hloc γ (e γ)) := by
          rw [hfa γ.1 γ.2]; simp [a, γ.2]
        have h2 : f γ * Complex.exp (hloc γ (e γ)) = a' (e γ) := by
          rw [h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        rw [Pi.sub_apply, h2, norm_sub_rev]
      rw [hseq_range (a' - f)]
      simp_rw [heq_res]
      refine (hE_bd f hf).trans ?_
      refine (mul_le_mul_of_nonneg_left hf_le zero_le).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (by linarith [hδ_contr])) zero_le
    exact ⟨f, hf, hf_le, hres⟩
  have hinterp_ψ : ∀ a' : ℂ → ℂ, seqNorm ψ p (Set.range e) a' < ∞ →
      ∃ f : ℂ → ℂ, MemFock ψ p f ∧ (∀ w ∈ Set.range e, f w = a' w) ∧
        fockNorm ψ p f ≤ ENNReal.ofReal C_ψ * seqNorm ψ p (Set.range e) a' := by
    intro a' ha'
    let step : (ℂ → ℂ) → (ℂ → ℂ) := fun u ↦
      if hu : seqNorm ψ p (Set.range e) u < ∞ then Classical.choose (hstep u hu) else 0
    let a_seq : ℕ → ℂ → ℂ := Nat.rec a' fun _ u ↦ u - step u
    let f_seq : ℕ → ℂ → ℂ := fun k ↦ step (a_seq k)
    have hind : ∀ k : ℕ,
        seqNorm ψ p (Set.range e) (a_seq k) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * seqNorm ψ p (Set.range e) a' ∧
        MemFock ψ p (f_seq k) ∧
        fockNorm ψ p (f_seq k) ≤
          ENNReal.ofReal (M₀ * Real.exp (96 * M) * (1 / 2 : ℝ) ^ k) *
            seqNorm ψ p (Set.range e) a' ∧
        (∀ z, a_seq k z = a' z - ∑ j ∈ Finset.range k, f_seq j z) := by
      intro k
      induction k with
      | zero =>
        have ha0 : seqNorm ψ p (Set.range e) (a_seq 0) < ∞ := ha'
        have hs0 := Classical.choose_spec (hstep (a_seq 0) ha0)
        have hf0_eq : f_seq 0 = Classical.choose (hstep (a_seq 0) ha0) := by
          simp only [f_seq, step, ha0, ↓reduceDIte]
        refine ⟨by simp [a_seq], ?_, ?_, fun z ↦ by simp [a_seq]⟩
        · rw [hf0_eq]; exact hs0.1
        · rw [hf0_eq]; simpa [a_seq] using hs0.2.1
      | succ k ih =>
        have hak_fin : seqNorm ψ p (Set.range e) (a_seq k) < ∞ :=
          ih.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha')
        have hsk := Classical.choose_spec (hstep (a_seq k) hak_fin)
        have hfk_eq : f_seq k = Classical.choose (hstep (a_seq k) hak_fin) := by
          simp only [f_seq, step, hak_fin, ↓reduceDIte]
        have ha_succ : a_seq (k + 1) = a_seq k - f_seq k := rfl
        have ha_norm : seqNorm ψ p (Set.range e) (a_seq (k + 1)) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * seqNorm ψ p (Set.range e) a' := by
          rw [ha_succ, hfk_eq]
          refine hsk.2.2.trans ((mul_le_mul_of_nonneg_left ih.1 zero_le).trans ?_)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), pow_succ']
        have ha_succ_fin : seqNorm ψ p (Set.range e) (a_seq (k + 1)) < ∞ :=
          ha_norm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha')
        have hsk1 := Classical.choose_spec (hstep (a_seq (k + 1)) ha_succ_fin)
        have hfk1_eq : f_seq (k + 1) = Classical.choose (hstep (a_seq (k + 1)) ha_succ_fin) := by
          simp only [f_seq, step, ha_succ_fin, ↓reduceDIte]
        refine ⟨ha_norm, ?_, ?_, fun z ↦ ?_⟩
        · rw [hfk1_eq]; exact hsk1.1
        · rw [hfk1_eq]
          refine hsk1.2.1.trans ((mul_le_mul_of_nonneg_left ha_norm zero_le).trans ?_)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
        · rw [ha_succ, Pi.sub_apply, ih.2.2.2 z, Finset.sum_range_succ]; ring
    have hsum_f : (∑' k : ℕ, fockNorm ψ p (f_seq k)) ≤
        ENNReal.ofReal C_ψ * seqNorm ψ p (Set.range e) a' := by
      calc ∑' k : ℕ, fockNorm ψ p (f_seq k)
          ≤ ∑' k : ℕ, ENNReal.ofReal (M₀ * Real.exp (96 * M) * (1 / 2 : ℝ) ^ k) *
              seqNorm ψ p (Set.range e) a' := tsum_le_tsum fun k ↦ (hind k).2.2.1
        _ = (∑' k : ℕ, ENNReal.ofReal (M₀ * Real.exp (96 * M) * (1 / 2 : ℝ) ^ k)) *
              seqNorm ψ p (Set.range e) a' := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (∑' k : ℕ, M₀ * Real.exp (96 * M) * (1 / 2 : ℝ) ^ k) *
              seqNorm ψ p (Set.range e) a' := by
            congr 1
            exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)).symm
        _ = ENNReal.ofReal C_ψ * seqNorm ψ p (Set.range e) a' := by
            rw [tsum_mul_left, tsum_geometric_two]
            congr 2; dsimp [C_ψ]; ring
    have hsum_lt : (∑' k : ℕ, fockNorm ψ p (f_seq k)) < ∞ :=
      hsum_f.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha')
    obtain ⟨hf_mem, hf_norm, hf_loc⟩ := fock_tsum_memFock hψ_bw hp (fun k ↦ (hind k).2.1) hsum_lt
    refine ⟨fun z ↦ ∑' k : ℕ, f_seq k z, hf_mem, fun w hw ↦ ?_, hf_norm.trans hsum_f⟩
    have ha_tend : Tendsto (fun N : ℕ ↦ a_seq N w) atTop (𝓝 0) := by
      have hbound : ∀ N : ℕ, ‖a_seq N w‖ ≤
          (1 / 2 : ℝ) ^ N * (seqNorm ψ p (Set.range e) a').toReal * Real.exp (ψ w) := fun N ↦ by
        have h1 := (seqNorm_apply_le hp (a_seq N) hw).trans (hind N).1
        rw [← ENNReal.ofReal_toReal ha'.ne, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ψ w)).le
        rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      have hlim_rhs : Tendsto (fun N : ℕ ↦
          (1 / 2 : ℝ) ^ N * (seqNorm ψ p (Set.range e) a').toReal * Real.exp (ψ w))
          atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_const _).mul_const _
      exact squeeze_zero_norm hbound hlim_rhs
    have ha_tend2 : Tendsto (fun N : ℕ ↦ a_seq N w) atTop
        (𝓝 (a' w - ∑' k : ℕ, f_seq k w)) := by
      have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f_seq k w) atTop
          (𝓝 (∑' k : ℕ, f_seq k w)) :=
        hf_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w)
      exact (tendsto_const_nhds.sub hlim_sum).congr fun N ↦ ((hind N).2.2.2 w).symm
    have heq0 : a' w - ∑' k : ℕ, f_seq k w = 0 := tendsto_nhds_unique ha_tend2 ha_tend
    exact (sub_eq_zero.mp heq0).symm
  have hmem_sInf : (C : ℝ≥0∞) ∈ {M : ℝ≥0∞ | ∀ a : ℂ → ℂ, seqNorm φ p (Set.range e) a < ∞ →
      ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ w ∈ Set.range e, f w = a w) ∧
        fockNorm φ p f ≤ M * seqNorm φ p (Set.range e) a} := by
    intro a ha
    have haψ : seqNorm ψ p (Set.range e) a ≤
        ENNReal.ofReal (Real.exp M) * seqNorm φ p (Set.range e) a :=
      seqNorm_le_of_abs_sub_le hsub_bd p (Set.range e) a
    obtain ⟨f, hfψ, hfa, hf_norm⟩ :=
      hinterp_ψ a (haψ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha))
    have hfφ : MemFock φ p f :=
      (memFock_iff_of_abs_sub_le hψ_cd.continuous.measurable
        hφ.subharmonic.continuous.measurable hsub_bd p f).mp hfψ
    refine ⟨f, hfφ, hfa, ?_⟩
    calc fockNorm φ p f
        ≤ ENNReal.ofReal (Real.exp M) * fockNorm ψ p f :=
          fockNorm_le_of_abs_sub_le hφ.subharmonic.continuous.measurable
            hψ_cd.continuous.measurable hsub_bd' p f
      _ ≤ ENNReal.ofReal (Real.exp M) * (ENNReal.ofReal C_ψ * seqNorm ψ p (Set.range e) a) := by
          gcongr
      _ ≤ ENNReal.ofReal (Real.exp M) *
            (ENNReal.ofReal C_ψ * (ENNReal.ofReal (Real.exp M) * seqNorm φ p (Set.range e) a)) := by
          gcongr
      _ = (C : ℝ≥0∞) * seqNorm φ p (Set.range e) a := by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [mul_right_comm (Real.exp M), ← Real.exp_add, two_mul]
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
  set r₀ : ℝ := min 1 (η / 2)
  have hr₀ : 0 < r₀ := lt_min one_pos (half_pos hη)
  have hM_pos : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨C_pt, _hC_pt, hpt⟩ := exists_local_pointwise_bound M r₀ hM_pos hr₀ (min_le_left _ _)
  set C_PP : ℝ := max 1 C_pt
  have hC_PP : 1 ≤ C_PP := le_max_left _ _
  have hPP : ∀ (Γ' : Set ℂ), (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → η ≤ dist a b) →
      ∀ g : ℂ → ℂ, MemFock φ p g → seqNorm φ p Γ' g ≤ ENNReal.ofReal C_PP * fockNorm φ p g := by
    intro Γ' hsep g hg
    by_cases hp' : p = ∞
    · subst hp'
      calc seqNorm φ ∞ Γ' g
          ≤ fockNorm φ ∞ g := by
            simp only [seqNorm, fockNorm, ↓reduceIte]
            exact iSup₂_le fun γ' _ ↦
              le_iSup (fun z ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))) γ'
        _ = ENNReal.ofReal 1 * fockNorm φ ∞ g := by simp
        _ ≤ ENNReal.ofReal C_PP * fockNorm φ ∞ g := by gcongr
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      set q : ℝ := p.toReal
      have hq : 0 < q := ENNReal.toReal_pos hp0 hp'
      have : Countable Γ' := (BOC.IsSeparated.countable ⟨η, hη, hsep⟩).to_subtype
      have hdisj : Pairwise fun a b : Γ' ↦ Disjoint (ball (a : ℂ) r₀) (ball (b : ℂ) r₀) :=
        fun a b hab ↦ (BOC.pairwiseDisjoint_ball_of_sep hsep a.2 b.2
          (Subtype.coe_ne_coe.mpr hab)).mono (ball_subset_ball (min_le_right _ _))
          (ball_subset_ball (min_le_right _ _))
      have hg_cont : Continuous fun w ↦ g w * (Real.exp (-φ w) : ℂ) :=
        hg.1.continuous.mul (Complex.continuous_ofReal.comp hφ.subharmonic.continuous.neg.rexp)
      let F : ℂ → ℝ≥0∞ := fun w ↦ ‖g w * (Real.exp (-φ w) : ℂ)‖ₑ ^ q
      have hterm : ∀ γ' : Γ', ENNReal.ofReal (‖g γ'‖ * Real.exp (-φ γ')) ^ q ≤
          ENNReal.ofReal C_pt ^ q * ∫⁻ w in ball (γ' : ℂ) r₀, F w := fun γ' ↦ by
        have h1 := hpt φ μ m hφ p hp hp' γ' g hg.1.differentiableOn
        have h2 := ENNReal.rpow_le_rpow h1 hq.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le] at h2
        refine h2.trans_eq ?_
        congr 1
        have hmeas : AEStronglyMeasurable (fun w ↦ g w * (Real.exp (-φ w) : ℂ))
            (volume.restrict (ball (γ' : ℂ) r₀)) :=
          (hg_cont.aestronglyMeasurable (μ := volume)).mono_measure Measure.restrict_le_self
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hmeas, one_div, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
      have hsum : ∑' γ' : Γ', ENNReal.ofReal (‖g γ'‖ * Real.exp (-φ γ')) ^ q ≤
          ENNReal.ofReal C_pt ^ q * fockNorm φ p g ^ q := by
        calc ∑' γ' : Γ', ENNReal.ofReal (‖g γ'‖ * Real.exp (-φ γ')) ^ q
            ≤ ∑' γ' : Γ', ENNReal.ofReal C_pt ^ q * ∫⁻ w in ball (γ' : ℂ) r₀, F w :=
              tsum_le_tsum hterm
          _ = ENNReal.ofReal C_pt ^ q * ∑' γ' : Γ', ∫⁻ w in ball (γ' : ℂ) r₀, F w :=
              ENNReal.tsum_mul_left
          _ = ENNReal.ofReal C_pt ^ q * ∫⁻ w in (⋃ γ' : Γ', ball (γ' : ℂ) r₀), F w := by
              rw [← lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
          _ ≤ ENNReal.ofReal C_pt ^ q * ∫⁻ w, F w := by
              gcongr; exact Measure.restrict_le_self
          _ = ENNReal.ofReal C_pt ^ q * fockNorm φ p g ^ q := by
              congr 1
              simp only [fockNorm, hp', ↓reduceIte]
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg_cont.aestronglyMeasurable,
                one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
      have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
      simp only [seqNorm, hp', ↓reduceIte]
      refine hpow.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  set C_h : ℝ := ((C₀ : ℝ) + 1) * δ⁻¹ * C_PP * (C_pk : ℝ)
  have _hC_h : 0 < C_h := by positivity
  set K : ℝ≥0 := Real.toNNReal ((C_pk : ℝ) + C_h)
  have hK : 0 < K := Real.lt_toNNReal_iff_coe_lt.mpr (by positivity)
  refine ⟨K, hK, fun Γ' hsep hC₀ γ hγ_dist ε hε hε1 ↦ ?_⟩
  obtain ⟨g, hg, hgγ, hg_norm⟩ := hpeak γ
  let a : ℂ → ℂ := fun z ↦ if z = γ then 0 else g z / (z - γ)
  have ha_le : seqNorm φ p Γ' a ≤ ENNReal.ofReal δ⁻¹ * seqNorm φ p Γ' g := by
    have hpt_a : ∀ γ' ∈ Γ', ‖a γ'‖ * Real.exp (-φ γ') ≤ δ⁻¹ * (‖g γ'‖ * Real.exp (-φ γ')) := by
      intro γ' hγ'
      have hd : δ ≤ ‖γ' - γ‖ := by simpa [dist_eq_norm, norm_sub_rev] using hγ_dist γ' hγ'
      have hne : γ' ≠ γ := fun h ↦ by linarith [show ‖γ' - γ‖ = 0 by simp [h]]
      simp only [a, hne, ↓reduceIte, norm_div]
      rw [div_eq_mul_inv, mul_comm ‖g γ'‖, mul_assoc]
      gcongr
    by_cases hp' : p = ∞
    · subst hp'
      simp only [seqNorm, ↓reduceIte, ENNReal.mul_iSup]
      refine iSup₂_le fun γ' hγ' ↦ le_iSup₂_of_le γ' hγ' ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt_a γ' hγ')
    · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
      simp only [seqNorm, hp', ↓reduceIte]
      have hsum : ∑' γ' : Γ', ENNReal.ofReal (‖a γ'‖ * Real.exp (-φ γ')) ^ p.toReal ≤
          ENNReal.ofReal δ⁻¹ ^ p.toReal *
            ∑' γ' : Γ', ENNReal.ofReal (‖g γ'‖ * Real.exp (-φ γ')) ^ p.toReal := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun γ' ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        refine ENNReal.rpow_le_rpow ?_ hq.le
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt_a γ'.1 γ'.2)
      have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow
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
  set ψ : ℂ → ℝ := fun z ↦ φ z + ε * ‖z - γ‖ ^ 2
  let f : ℂ → ℂ := fun z ↦ g z - (z - γ) * h z
  have hf_diff : Differentiable ℂ f := hg.1.sub ((differentiable_id.sub_const γ).mul hh.1)
  have hfγ : f γ = (Real.exp (φ γ) : ℂ) := by simp [f, hgγ]
  have hfΓ' : ∀ γ' ∈ Γ', f γ' = 0 := by
    intro γ' hγ'
    have hd : δ ≤ dist γ γ' := hγ_dist γ' hγ'
    have hne : γ' ≠ γ := fun h_eq ↦ by linarith [show dist γ γ' = 0 by simp [h_eq]]
    have hsub_ne : γ' - γ ≠ 0 := sub_ne_zero.mpr hne
    simp [f, hhΓ' γ' hγ', a, hne, mul_div_cancel₀ _ hsub_ne]
  have hε_half_ge1 : 1 ≤ ε ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hε.le, one_le_inv₀ (Real.rpow_pos_of_pos hε _)]
    exact Real.rpow_le_one hε.le hε1 (by positivity)
  have hpt_exp : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-ε * t ^ 2) ≤ ε ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have h1 : 2 * ε * t ^ 2 ≤ Real.exp (2 * ε * t ^ 2) := by
      linarith [Real.add_one_le_exp (2 * ε * t ^ 2)]
    have hsq : (Real.sqrt (2 * ε) * t) ^ 2 ≤ (Real.exp (ε * t ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      simpa [mul_assoc] using h1
    have hle1 : Real.sqrt (2 * ε) * t ≤ Real.exp (ε * t ^ 2) := by
      nlinarith [Real.sqrt_nonneg (2 * ε), Real.exp_pos (ε * t ^ 2)]
    have hle2 : Real.sqrt ε * t ≤ Real.exp (ε * t ^ 2) :=
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) ht).trans hle1
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hle3 : t * Real.exp (-ε * t ^ 2) ≤ (Real.sqrt ε)⁻¹ := by
      rw [show -ε * t ^ 2 = -(ε * t ^ 2) by ring, Real.exp_neg]
      calc t * (Real.exp (ε * t ^ 2))⁻¹
          = (Real.sqrt ε)⁻¹ * (Real.sqrt ε * t) * (Real.exp (ε * t ^ 2))⁻¹ := by
            field_simp [hsqrt_pos.ne']
        _ ≤ (Real.sqrt ε)⁻¹ * Real.exp (ε * t ^ 2) * (Real.exp (ε * t ^ 2))⁻¹ := by gcongr
        _ = (Real.sqrt ε)⁻¹ := by field_simp [(Real.exp_pos _).ne']
    refine hle3.trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε.le]
  have hf_g_le : fockNorm ψ p g ≤ ENNReal.ofReal ((C_pk : ℝ) * ε ^ (-(1 / 2 : ℝ))) := by
    have hle_φ : fockNorm ψ p g ≤ fockNorm φ p g := by
      by_cases hp' : p = ∞
      · simp only [fockNorm, hp', ↓reduceIte]
        refine iSup_le fun z ↦ le_iSup_of_le z (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp [ψ]; linarith [mul_nonneg hε.le (sq_nonneg ‖z - γ‖)]))
          (norm_nonneg _)
      · simp only [fockNorm, hp', ↓reduceIte]
        refine eLpNorm_mono_eNorm_ae ?_ (ae_of_all _ fun z ↦ ?_)
        · exact (hg.1.continuous.mul (Complex.continuous_ofReal.comp
            ((hφ.subharmonic.continuous.add
              (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).neg.rexp))
            ).aestronglyMeasurable
        · rw [eNorm_le_iff_norm_le, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by dsimp [ψ]; linarith [mul_nonneg hε.le (sq_nonneg ‖z - γ‖)]))
            (norm_nonneg _)
    calc fockNorm ψ p g
        ≤ fockNorm φ p g := hle_φ
      _ ≤ (C_pk : ℝ≥0∞) := hg_norm
      _ = ENNReal.ofReal (C_pk : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal ((C_pk : ℝ) * ε ^ (-(1 / 2 : ℝ))) :=
          ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right C_pk.coe_nonneg hε_half_ge1)
  have hf_h_le : fockNorm ψ p (fun z ↦ (z - γ) * h z) ≤
      ENNReal.ofReal (C_h * ε ^ (-(1 / 2 : ℝ))) := by
    have hpt_z : ∀ z : ℂ, ‖(z - γ) * h z‖ * Real.exp (-ψ z) ≤
        ε ^ (-(1 / 2 : ℝ)) * (‖h z‖ * Real.exp (-φ z)) := fun z ↦ by
      rw [norm_mul]
      have hhexp : Real.exp (-ψ z) = Real.exp (-ε * ‖z - γ‖ ^ 2) * Real.exp (-φ z) := by
        rw [← Real.exp_add]; congr 1; dsimp [ψ]; ring
      rw [hhexp]
      calc ‖z - γ‖ * ‖h z‖ * (Real.exp (-ε * ‖z - γ‖ ^ 2) * Real.exp (-φ z))
          = (‖z - γ‖ * Real.exp (-ε * ‖z - γ‖ ^ 2)) * (‖h z‖ * Real.exp (-φ z)) := by ring
        _ ≤ ε ^ (-(1 / 2 : ℝ)) * (‖h z‖ * Real.exp (-φ z)) := by
            gcongr; exact hpt_exp ‖z - γ‖ (norm_nonneg _)
    have hle_h : fockNorm ψ p (fun z ↦ (z - γ) * h z) ≤
        ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) * fockNorm φ p h := by
      by_cases hp' : p = ∞
      · simp only [fockNorm, hp', ↓reduceIte, ENNReal.mul_iSup]
        refine iSup_le fun z ↦ le_iSup_of_le z ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt_z z)
      · simp only [fockNorm, hp', ↓reduceIte]
        have hψ_cont : Continuous ψ := hφ.subharmonic.continuous.add
          (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
        have hm1 : AEStronglyMeasurable
            (fun z ↦ (z - γ) * h z * (Real.exp (-ψ z) : ℂ)) volume :=
          (((continuous_id.sub continuous_const).mul hh.1.continuous).mul
            (Complex.continuous_ofReal.comp hψ_cont.neg.rexp)).aestronglyMeasurable
        calc eLpNorm (fun z ↦ (z - γ) * h z * (Real.exp (-ψ z) : ℂ)) p volume
            ≤ eLpNorm ((ε ^ (-(1 / 2 : ℝ)) : ℝ) •
                fun z ↦ h z * (Real.exp (-φ z) : ℂ)) p volume := by
              refine eLpNorm_mono_eNorm_ae hm1 (ae_of_all _ fun z ↦ ?_)
              rw [eNorm_le_iff_norm_le]
              simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
                abs_of_pos (Real.rpow_pos_of_pos hε _), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              simpa [norm_mul] using hpt_z z
          _ = ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) *
                eLpNorm (fun z ↦ h z * (Real.exp (-φ z) : ℂ)) p volume := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
                abs_of_pos (Real.rpow_pos_of_pos hε _)]
    refine hle_h.trans ((mul_le_mul_of_nonneg_left hh_norm_le zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm (ε ^ (-(1 / 2 : ℝ)))]
  have hf_norm : fockNorm ψ p f ≤ K * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
    have heq : f = g + (-1 : ℂ) • (fun z ↦ (z - γ) * h z) := by
      ext z; simp [f, sub_eq_add_neg]
    calc fockNorm ψ p f
        ≤ fockNorm ψ p g + fockNorm ψ p ((-1 : ℂ) • fun z ↦ (z - γ) * h z) := by
          rw [heq]; exact fockNorm_add_le ψ hp _ _
      _ = fockNorm ψ p g + fockNorm ψ p (fun z ↦ (z - γ) * h z) := by
          rw [fockNorm_smul]; simp
      _ ≤ ENNReal.ofReal ((C_pk : ℝ) * ε ^ (-(1 / 2 : ℝ))) +
            ENNReal.ofReal (C_h * ε ^ (-(1 / 2 : ℝ))) := add_le_add hf_g_le hf_h_le
      _ = K * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  exact ⟨f, ⟨hf_diff, hf_norm.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩, hfγ, hfΓ', hf_norm⟩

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
