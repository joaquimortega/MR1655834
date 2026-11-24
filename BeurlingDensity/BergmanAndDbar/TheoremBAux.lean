import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# M03 (auxiliary) — Theorem B, diagonal lower bound, and uniform peak functions

Proves `theoremB_aux`, `bergmanKernel_diag_lower_aux`, `exists_uniform_peak_aux`, and supporting
Bergman kernel helpers for `BeurlingDensity/BergmanAndDbar.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Shared `L²` and `lintegral` helpers -/

private lemma sqrt_exp_two (x : ℝ) : Real.sqrt (Real.exp (2 * x)) = Real.exp x := by
  rw [show 2 * x = x + x by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

private lemma l2_norm_le_sqrt_of_sq_le {μ : Measure ℂ} {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hsq : ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
  have h1 : eLpNorm f 2 μ ≤ (ENNReal.ofReal C) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
      ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow hsq (by norm_num)
  rwa [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)]

private lemma eLpNorm_two_le_sqrt_of_lintegral {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hsq : ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) ≤ ENNReal.ofReal C) :
    eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) 2 volume ≤ ENNReal.ofReal (Real.sqrt C) := by
  refine l2_norm_le_sqrt_of_sq_le ?_ hC ?_
  · simpa only [neg_one_mul] using aeStronglyMeasurable_mul_exp hφ hf (-1)
  · simpa only [eNorm_mul_exp_sq] using hsq

/-! ### Bergman kernel uniqueness, existence, and extremal inequality -/

private lemma continuous_mul_exp_ae_eq (φ : ℂ → ℝ) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hae : (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
      fun z ↦ g z * (Real.exp (-φ z) : ℂ)) : f = g := by
  have hae' : f =ᵐ[volume.restrict univ] g := by
    rw [Measure.restrict_univ]
    exact hae.mono fun z hz ↦ mul_right_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hz
  exact funext fun z ↦ Measure.eqOn_open_of_ae_eq hae' isOpen_univ hf.continuousOn
    hg.continuousOn (mem_univ z)

/-- Uniqueness of the Bergman kernel for `𝓕^2_φ`. -/
theorem isBergmanKernel_unique {φ : ℂ → ℝ} {K₁ K₂ : ℂ → ℂ → ℂ}
    (hK₁ : IsBergmanKernel φ K₁) (hK₂ : IsBergmanKernel φ K₂) : K₁ = K₂ := by
  ext z ζ
  have h1 : K₁ z ζ = ∫ w, K₂ z w * K₁ w ζ * (Real.exp (-2 * φ w) : ℂ) :=
    hK₂.2.2 (fun w ↦ K₁ w ζ) (hK₁.1 ζ) z
  have h2 : conj (K₁ z ζ) = ∫ w, K₁ ζ w * K₂ w z * (Real.exp (-2 * φ w) : ℂ) := by
    rw [h1, ← integral_conj]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [map_mul, Complex.conj_ofReal, ← hK₁.2.1 ζ w, ← hK₂.2.1 w z]; ring
  have h3 : K₂ ζ z = ∫ w, K₁ ζ w * K₂ w z * (Real.exp (-2 * φ w) : ℂ) :=
    hK₁.2.2 (fun w ↦ K₂ w z) (hK₂.1 z) ζ
  rw [← h3] at h2
  calc K₁ z ζ = conj (conj (K₁ z ζ)) := (conj_conj _).symm
    _ = conj (K₂ ζ z) := by rw [h2]
    _ = K₂ z ζ := (hK₂.2.1 z ζ).symm

private lemma fockSubspace_norm_eq {φ : ℂ → ℝ} (hφc : Continuous φ)
    {x : fockSubspace φ hφc} {f : ℂ → ℂ}
    (hae : (x.1 : ℂ → ℂ) =ᵐ[volume] fun z ↦ f z * (Real.exp (-φ z) : ℂ)) :
    fockNorm φ 2 f = ENNReal.ofReal ‖x‖ := by
  simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
  rw [← eLpNorm_congr_ae hae, show ‖x‖ = ‖x.1‖ from rfl, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]

private def fockRep {φ : ℂ → ℝ} (hφc : Continuous φ) (x : fockSubspace φ hφc) : ℂ → ℂ :=
  Classical.choose x.2

private lemma fockRep_spec {φ : ℂ → ℝ} (hφc : Continuous φ) (x : fockSubspace φ hφc) :
    MemFock φ 2 (fockRep hφc x) ∧
      ∀ᵐ z ∂volume, (x.1 : ℂ → ℂ) z = fockRep hφc x z * (Real.exp (-φ z) : ℂ) :=
  Classical.choose_spec x.2

private lemma fockRep_add {φ : ℂ → ℝ} (hφc : Continuous φ) (x y : fockSubspace φ hφc) :
    fockRep hφc (x + y) = fun z ↦ fockRep hφc x z + fockRep hφc y z := by
  have hxy := fockRep_spec hφc (x + y)
  have hx := fockRep_spec hφc x
  have hy := fockRep_spec hφc y
  refine continuous_mul_exp_ae_eq φ hxy.1.1.continuous
    (hx.1.1.continuous.add hy.1.1.continuous) ?_
  filter_upwards [hxy.2, hx.2, hy.2, Lp.coeFn_add x.1 y.1] with z hz1 hzx hzy hadd
  have hcoe : (x + y).1 = x.1 + y.1 := rfl
  rw [hcoe] at hz1; rw [← hz1, hadd, Pi.add_apply, hzx, hzy]; ring

private lemma fockRep_smul {φ : ℂ → ℝ} (hφc : Continuous φ) (c : ℂ) (x : fockSubspace φ hφc) :
    fockRep hφc (c • x) = fun z ↦ c * fockRep hφc x z := by
  have hcx := fockRep_spec hφc (c • x)
  have hx := fockRep_spec hφc x
  refine continuous_mul_exp_ae_eq φ hcx.1.1.continuous
    (continuous_const.mul hx.1.1.continuous) ?_
  filter_upwards [hcx.2, hx.2, Lp.coeFn_smul c x.1] with z hz1 hzx hsmul
  have hcoe : (c • x).1 = c • x.1 := rfl
  rw [hcoe] at hz1; rw [← hz1, hsmul, Pi.smul_apply, smul_eq_mul, hzx]; ring

private lemma fockRep_memLp {φ : ℂ → ℝ} (hφc : Continuous φ) {f : ℂ → ℂ} (hf : MemFock φ 2 f) :
    MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  rw [memLp_two_mul_exp_iff hφc hf.1.continuous.aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral hφc hf.1.continuous.aestronglyMeasurable]
  exact ENNReal.pow_lt_top (by simpa [fockNorm] using hf.2)

private lemma integrable_mul_conj_exp {φ : ℂ → ℝ} (hφc : Continuous φ) {f g : ℂ → ℂ}
    (hf : MemFock φ 2 f) (hg : MemFock φ 2 g) :
    Integrable (fun w ↦ f w * conj (g w) * (Real.exp (-2 * φ w) : ℂ)) := by
  have hfl := fockRep_memLp hφc hf
  have hgl := fockRep_memLp hφc hg
  have hg_conj : MemLp (fun w ↦ conj (g w * (Real.exp (-φ w) : ℂ))) 2 volume :=
    (eLpNorm_mono (Complex.conjCLE.continuous.comp_aestronglyMeasurable hgl.aestronglyMeasurable)
      fun w ↦ by simp).trans_lt hgl
  refine (hfl.integrable_mul hg_conj).congr (.of_forall fun w ↦ ?_)
  simp only [Pi.mul_apply, map_mul, Complex.conj_ofReal]
  rw [show f w * (Real.exp (-φ w) : ℂ) * (conj (g w) * (Real.exp (-φ w) : ℂ)) =
      f w * conj (g w) * ((Real.exp (-φ w) * Real.exp (-φ w) : ℝ) : ℂ) by push_cast; ring,
    ← Real.exp_add]
  congr 3; ring

private lemma memFock_eq_of_rep_eq {φ : ℂ → ℝ} (hφc : Continuous φ) {f g : ℂ → ℂ}
    (hf : MemFock φ 2 f) (hg : MemFock φ 2 g)
    (hrep : ∀ h : ℂ → ℂ, MemFock φ 2 h →
      ∫ w, h w * conj (f w) * (Real.exp (-2 * φ w) : ℂ) =
        ∫ w, h w * conj (g w) * (Real.exp (-2 * φ w) : ℂ)) : f = g := by
  let diff : ℂ → ℂ := fun w ↦ f w - g w
  have hdiff_mem : MemFock φ 2 diff := by
    simpa only [diff, sub_eq_add_neg] using memFock_add one_le_two hf
      (by simpa using memFock_smul (-1 : ℂ) hg)
  have hzero_int : ∫ w, diff w * conj (diff w) * (Real.exp (-2 * φ w) : ℂ) = 0 := by
    have heq : (fun w ↦ diff w * conj (diff w) * (Real.exp (-2 * φ w) : ℂ)) =
        fun w ↦ diff w * conj (f w) * (Real.exp (-2 * φ w) : ℂ) -
          diff w * conj (g w) * (Real.exp (-2 * φ w) : ℂ) := by
      ext w; simp only [diff, map_sub]; ring
    rw [heq, integral_sub (integrable_mul_conj_exp hφc hdiff_mem hf)
      (integrable_mul_conj_exp hφc hdiff_mem hg), hrep diff hdiff_mem, sub_self]
  have hi := integrable_mul_conj_exp hφc hdiff_mem hdiff_mem
  have hre_eq : ∀ w, (diff w * conj (diff w) * (Real.exp (-2 * φ w) : ℂ)).re =
      ‖diff w‖ ^ 2 * Real.exp (-2 * φ w) := fun w ↦ by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hi_real : Integrable (fun w ↦ ‖diff w‖ ^ 2 * Real.exp (-2 * φ w)) :=
    (Complex.reCLM.integrable_comp hi).congr (.of_forall fun w ↦ hre_eq w)
  have hre0 : ∫ w, ‖diff w‖ ^ 2 * Real.exp (-2 * φ w) = 0 := by
    have h1 := (Complex.reCLM.integral_comp_comm hi).trans (congrArg Complex.re hzero_int)
    simp only [Complex.reCLM_apply, Complex.zero_re] at h1
    exact (integral_congr_ae (.of_forall fun w ↦ (hre_eq w).symm)).trans h1
  have hnorm0 : ∫⁻ w, ENNReal.ofReal (‖diff w‖ ^ 2 * Real.exp (-2 * φ w)) = 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi_real (.of_forall fun _ ↦ by positivity), hre0,
      ENNReal.ofReal_zero]
  have hm_nn : Measurable fun w ↦ ENNReal.ofReal (‖diff w‖ ^ 2 * Real.exp (-2 * φ w)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hdiff_mem.1.continuous.norm.pow 2).mul (hφc.const_mul (-2)).rexp).measurable
  have hae0 : diff =ᵐ[volume.restrict univ] fun _ ↦ 0 := by
    rw [lintegral_eq_zero_iff hm_nn] at hnorm0
    rw [Measure.restrict_univ]
    filter_upwards [hnorm0] with w hw
    have hsq0 : ‖diff w‖ ^ 2 ≤ 0 := (mul_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hw)).elim
      (fun h ↦ absurd h.2 (not_le.mpr (Real.exp_pos _))) (fun h ↦ h.1)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (diff w)])
  ext w
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae0 isOpen_univ
    hdiff_mem.1.continuous.continuousOn continuous_zero.continuousOn (mem_univ w))

private lemma memFock_inner_eq {φ : ℂ → ℝ} (hφc : Continuous φ) (x y : fockSubspace φ hφc) :
    inner ℂ x y = ∫ w, fockRep hφc y w * conj (fockRep hφc x w) * (Real.exp (-2 * φ w) : ℂ) := by
  change inner ℂ x.1 y.1 = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(fockRep_spec hφc x).2, (fockRep_spec hφc y).2] with w hwx hwy
  rw [hwx, hwy, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  have hexp : (Real.exp (-φ w) : ℂ) * (Real.exp (-φ w) : ℂ) = (Real.exp (-2 * φ w) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  calc conj (fockRep hφc x w) * (Real.exp (-φ w) : ℂ) *
        (fockRep hφc y w * (Real.exp (-φ w) : ℂ))
      = fockRep hφc y w * conj (fockRep hφc x w) *
          ((Real.exp (-φ w) : ℂ) * (Real.exp (-φ w) : ℂ)) := by ring
    _ = fockRep hφc y w * conj (fockRep hφc x w) * (Real.exp (-2 * φ w) : ℂ) := by rw [hexp]

/-- Existence of the Bergman kernel for any bounded-Laplacian weight. -/
theorem exists_isBergmanKernel {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K := by
  have hφc := hφ.subharmonic.continuous
  obtain ⟨C₀, hC₀, hpt⟩ := lemma1_pointwise M (hφ.hm.trans_le hφ.hmM)
  let S := fockSubspace φ hφc
  have : CompleteSpace S := (isClosed_fockSubspace hφ).completeSpace_coe
  let evLin : ℂ → S →ₗ[ℂ] ℂ := fun ζ ↦
    { toFun := fun x ↦ fockRep hφc x ζ
      map_add' := fun x y ↦ by rw [fockRep_add]
      map_smul' := fun c x ↦ by rw [fockRep_smul]; rfl }
  let ev : ℂ → StrongDual ℂ S := fun ζ ↦
    (evLin ζ).mkContinuous (C₀ * Real.exp (φ ζ)) fun x ↦ by
      have hx := fockRep_spec hφc x
      have h1 := hpt φ μ m hφ 2 one_le_two (fockRep hφc x) hx.1 ζ
      rw [fockSubspace_norm_eq hφc hx.2, ← ENNReal.ofReal_mul hC₀.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      calc ‖evLin ζ x‖ = (‖fockRep hφc x ζ‖ * Real.exp (-φ ζ)) * Real.exp (φ ζ) := by
            simp only [evLin, LinearMap.coe_mk, AddHom.coe_mk]
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ (C₀ * ‖x‖) * Real.exp (φ ζ) := by gcongr
        _ = C₀ * Real.exp (φ ζ) * ‖x‖ := by ring
  let k : ℂ → S := fun ζ ↦ (InnerProductSpace.toDual ℂ S).symm (ev ζ)
  let K : ℂ → ℂ → ℂ := fun z ζ ↦ fockRep hφc (k ζ) z
  have hev_eq : ∀ ζ (x : S), inner ℂ (k ζ) x = fockRep hφc x ζ := fun ζ x ↦ by
    simp [k, ev, evLin]
  have hsym : ∀ z ζ : ℂ, K z ζ = conj (K ζ z) := fun z ζ ↦ by
    rw [show K z ζ = inner ℂ (k z) (k ζ) from (hev_eq z (k ζ)).symm,
      show K ζ z = inner ℂ (k ζ) (k z) from (hev_eq ζ (k z)).symm,
      memFock_inner_eq, memFock_inner_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [map_mul, Complex.conj_ofReal, conj_conj]; ring
  refine ⟨K, fun ζ ↦ (fockRep_spec hφc (k ζ)).1, hsym, fun f hf z ↦ ?_⟩
  have hf_lp := fockRep_memLp hφc hf
  let x : S := ⟨hf_lp.toLp, f, hf, hf_lp.coeFn_toLp⟩
  have hfx_eq : fockRep hφc x = f := by
    refine continuous_mul_exp_ae_eq φ (fockRep_spec hφc x).1.1.continuous hf.1.continuous ?_
    filter_upwards [(fockRep_spec hφc x).2, hf_lp.coeFn_toLp] with w hw1 hw2
    rw [← hw1]; exact hw2
  calc f z = fockRep hφc x z := by rw [hfx_eq]
    _ = inner ℂ (k z) x := (hev_eq z x).symm
    _ = ∫ ζ, fockRep hφc x ζ * conj (fockRep hφc (k z) ζ) * (Real.exp (-2 * φ ζ) : ℂ) :=
        memFock_inner_eq hφc (k z) x
    _ = ∫ ζ, K z ζ * f ζ * (Real.exp (-2 * φ ζ) : ℂ) := by
        refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
        dsimp only; rw [hfx_eq, show fockRep hφc (k z) ζ = K ζ z from rfl, ← hsym z ζ]; ring

/-- Extremal Cauchy–Schwarz bound and reality on the diagonal for any Bergman kernel. -/
lemma bergmanKernel_diag_cs_le {φ : ℂ → ℝ} (hφc : Continuous φ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {f : ℂ → ℂ} (hf : MemFock φ 2 f) (z : ℂ) :
    (K z z).im = 0 ∧ ‖f z‖ ^ 2 ≤ (K z z).re * (fockNorm φ 2 f).toReal ^ 2 := by
  refine ⟨Complex.conj_eq_iff_im.mp (hK.2.1 z z).symm, ?_⟩
  have hf_lp := fockRep_memLp hφc hf
  have hk_lp := fockRep_memLp hφc (hK.1 z)
  let F_lp : Lp ℂ 2 volume := hf_lp.toLp
  let K_lp : Lp ℂ 2 volume := hk_lp.toLp
  have hexp : ∀ ζ, (Real.exp (-φ ζ) : ℂ) * (Real.exp (-φ ζ) : ℂ) = (Real.exp (-2 * φ ζ) : ℂ) :=
    fun ζ ↦ by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hfz : f z = inner ℂ K_lp F_lp := by
    rw [hK.2.2 f hf z, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp, hk_lp.coeFn_toLp] with ζ hζf hζk
    rw [hζf, hζk, RCLike.inner_apply', map_mul, Complex.conj_ofReal, ← hK.2.1 z ζ, ← hexp ζ]
    ring
  have hk_re : ‖K_lp‖ ^ 2 = (K z z).re := by
    have h1 : inner ℂ K_lp K_lp = K z z := by
      rw [hK.2.2 _ (hK.1 z) z, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk_lp.coeFn_toLp] with ζ hζk
      rw [hζk, RCLike.inner_apply', map_mul, Complex.conj_ofReal, ← hK.2.1 z ζ, ← hexp ζ]; ring
    have h2 : ((‖K_lp‖ ^ 2 : ℝ) : ℂ) = K z z := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) K_lp).symm.trans h1
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h2)
  have hfnorm : ‖F_lp‖ = (fockNorm φ 2 f).toReal := by
    simp only [F_lp, Lp.norm_toLp, fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
  have hcs : ‖f z‖ ≤ ‖K_lp‖ * ‖F_lp‖ := by rw [hfz]; exact norm_inner_le_norm K_lp F_lp
  calc ‖f z‖ ^ 2 ≤ (‖K_lp‖ * ‖F_lp‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖K_lp‖ ^ 2 * ‖F_lp‖ ^ 2 := by ring
    _ = (K z z).re * (fockNorm φ 2 f).toReal ^ 2 := by rw [hk_re, hfnorm]

/-! ### Theorem B for `C²` weights -/

private def peakKernel : ℂ → ℝ := BOC.kernel (1 / 16 : ℝ) (1 / 4 : ℝ)

private lemma peakKernel_props :
    ContDiff ℝ (⊤ : ℕ∞) peakKernel ∧ (∀ u, 0 ≤ peakKernel u) ∧
    (∀ u, 1 / 2 ≤ ‖u‖ → peakKernel u = 0) ∧ (∫ u, peakKernel u = 1) ∧
    (∃ B₀ B₁ : ℝ, 0 < B₀ ∧ 0 ≤ B₁ ∧
      (∀ u, peakKernel u ≤ B₀) ∧ (∀ u, ‖dbar (BOC.cplx peakKernel) u‖ ≤ B₁)) := by
  have ha : (0 : ℝ) < 1 / 16 := by norm_num
  have hab : (1 / 16 : ℝ) < 1 / 4 := by norm_num
  have hcd : ContDiff ℝ (⊤ : ℕ∞) peakKernel := BOC.contDiff_kernel _ _
  have hsupp : ∀ u, 1 / 2 ≤ ‖u‖ → peakKernel u = 0 := fun u hu ↦
    BOC.kernel_eq_zero hab (by nlinarith)
  have hcs_d : HasCompactSupport (dbar (BOC.cplx peakKernel)) := by
    refine BOC.hasCompactSupport_dbar ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (1 / 2)) ?_
    intro u hu; rw [mem_closedBall, dist_zero_right]; by_contra hlt
    exact hu (by dsimp [BOC.cplx]; rw [hsupp u (not_le.mp hlt).le, Complex.ofReal_zero])
  have hcont_d : Continuous (dbar (BOC.cplx peakKernel)) := by
    rw [show dbar (BOC.cplx peakKernel) = BOC.dbar (BOC.cplx peakKernel) from rfl]
    exact (BOC.contDiff_dbar ((BOC.contDiff_cplx hcd).of_le (by norm_num))).continuous
  obtain ⟨B₁, hB₁⟩ := hcont_d.bounded_above_of_compact_support hcs_d
  refine ⟨hcd, BOC.kernel_nonneg ha hab, hsupp, BOC.integral_kernel ha hab,
    (Real.pi * (1 / 16 : ℝ))⁻¹, max B₁ 0, by positivity, le_max_right _ _,
    BOC.kernel_le ha hab, fun u ↦ (hB₁ u).trans (le_max_left _ _)⟩

private lemma dbar_cplx_norm_le {α : ℂ → ℝ} {z : ℂ} :
    ‖dbar (BOC.cplx α) z‖ ≤ ‖fderiv ℝ α z‖ := by
  rw [dbar, BOC.fderiv_cplx]
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have h1 : ‖((fderiv ℝ α z 1 : ℝ) : ℂ)‖ ≤ ‖fderiv ℝ α z‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; simpa using (fderiv ℝ α z).le_opNorm 1
  have hI : ‖I * ((fderiv ℝ α z I : ℝ) : ℂ)‖ ≤ ‖fderiv ℝ α z‖ := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa using (fderiv ℝ α z).le_opNorm I
  calc ‖(1 / 2 : ℂ) * (((fderiv ℝ α z 1 : ℝ) : ℂ) + I * ((fderiv ℝ α z I : ℝ) : ℂ))‖
      = (1 / 2 : ℝ) * ‖((fderiv ℝ α z 1 : ℝ) : ℂ) + I * ((fderiv ℝ α z I : ℝ) : ℂ)‖ := by
        rw [norm_mul]; simp
    _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ α z‖ + ‖fderiv ℝ α z‖) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add h1 hI)
    _ = ‖fderiv ℝ α z‖ := by ring

private lemma dbar_two_cplx_sub_conj_holo {φ : ℂ → ℝ} {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (hφ : DifferentiableAt ℝ φ z) (hh : DifferentiableOn ℂ h U) :
    dbar (fun w ↦ 2 * (φ w : ℂ) - conj (h w)) z =
      2 * dbar (BOC.cplx (fun w ↦ φ w - (h w).re)) z := by
  have hh_at : DifferentiableAt ℂ h z := hh.differentiableAt (hU.mem_nhds hz)
  have hhR : DifferentiableAt ℝ h z := hh_at.restrictScalars ℝ
  have hconjR : DifferentiableAt ℝ (fun w ↦ conj (h w)) z := BOC.differentiableAt_conj hhR
  have hcφ : DifferentiableAt ℝ (BOC.cplx φ) z := ofRealCLM.differentiableAt.comp z hφ
  have hc2φ : DifferentiableAt ℝ (fun w ↦ 2 * (φ w : ℂ)) z := hcφ.const_mul 2
  have hre : BOC.cplx (fun w ↦ (h w).re) = fun w ↦ (1 / 2 : ℂ) * (h w + conj (h w)) := by
    ext w; apply Complex.ext
    · simp [BOC.cplx]; ring
    · simp [BOC.cplx]
  have hreR : DifferentiableAt ℝ (BOC.cplx (fun w ↦ (h w).re)) z := by
    rw [hre]; exact (hhR.add hconjR).const_mul _
  have hcsub : BOC.cplx (fun w ↦ φ w - (h w).re) =
      fun w ↦ BOC.cplx φ w - BOC.cplx (fun u ↦ (h u).re) w := by ext w; simp [BOC.cplx]
  rw [dbar_eq_boc_dbar, dbar_eq_boc_dbar, BOC.dbar_sub hc2φ hconjR,
    show (fun w ↦ 2 * (φ w : ℂ)) = fun w ↦ 2 * BOC.cplx φ w from rfl,
    BOC.dbar_const_mul 2 hcφ, BOC.dbar_conj hhR, hcsub, BOC.dbar_sub hcφ hreR, hre,
    show (fun w ↦ (1 / 2 : ℂ) * (h w + conj (h w))) =
      fun w ↦ (1 / 2 : ℂ) * ((h + fun u ↦ conj (h u)) w) from rfl,
    BOC.dbar_const_mul _ (hhR.add hconjR),
    show (h + fun u ↦ conj (h u)) = fun w ↦ h w + conj (h w) from rfl,
    BOC.dbar_add hhR hconjR, BOC.dbar_eq_zero_of_differentiableAt hh_at, BOC.dbar_conj hhR]
  ring

private lemma local_reproducing_integral {f h : ℂ → ℂ} {ζ₀ : ℂ}
    (hf : Differentiable ℂ f) (hh : DifferentiableOn ℂ h (ball ζ₀ 2)) (hh₀ : h ζ₀ = 0) :
    ∫ w, (peakKernel (w - ζ₀) : ℂ) * (f w * Complex.exp (-h w)) = f ζ₀ := by
  have ⟨hpk_cd, _, hpk_supp, hpk_int, _⟩ := peakKernel_props
  let F : ℂ → ℂ := fun w ↦ f w * Complex.exp (-h w)
  have hF_diff : DifferentiableOn ℂ F (ball ζ₀ 2) := hf.differentiableOn.mul hh.neg.cexp
  let Gint : ℂ → ℂ := fun w ↦ (peakKernel (w - ζ₀) : ℂ) * F w
  have hG_supp : ∀ w ∉ ball ζ₀ 1, Gint w = 0 := fun w hw ↦ by
    have h1 : 1 ≤ dist w ζ₀ := not_lt.mp (by simpa [mem_ball] using hw)
    simp [Gint, hpk_supp (w - ζ₀) (by rw [← dist_eq_norm]; linarith)]
  have hG_int_ball : IntegrableOn Gint (ball ζ₀ 1) := by
    have hcs : ContinuousOn Gint (closedBall ζ₀ 1) :=
      (Complex.continuous_ofReal.comp (hpk_cd.continuous.comp
        (continuous_id.sub continuous_const))).continuousOn.mul
        (hF_diff.continuousOn.mono (closedBall_subset_ball (by norm_num)))
    exact (hcs.integrableOn_compact (isCompact_closedBall ζ₀ 1)).mono_set ball_subset_closedBall
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG_supp,
    BOC.setIntegral_ball_eq_intervalIntegral_circleAverage ζ₀ zero_le_one hG_int_ball]
  let ρ : ℝ → ℝ := fun s ↦ BOC.planeProfile (1 / 16 : ℝ) (1 / 4 : ℝ) (s ^ 2) / Real.pi
  have hcircle : ∀ s ∈ uIcc (0 : ℝ) 1,
      (2 * Real.pi * s) • Real.circleAverage Gint ζ₀ s =
        (2 * Real.pi * s * ρ s : ℝ) • f ζ₀ := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    have hsub : closedBall ζ₀ |s| ⊆ ball ζ₀ 2 := by
      rw [abs_of_nonneg hs.1]; exact closedBall_subset_ball (by linarith [hs.2])
    have hpk_sph : ∀ w ∈ sphere ζ₀ |s|, peakKernel (w - ζ₀) = ρ s := fun w hw ↦ by
      rw [mem_sphere, dist_eq_norm] at hw; simp only [peakKernel, BOC.kernel, ρ]; rw [hw, sq_abs]
    have hcongr : Real.circleAverage Gint ζ₀ s = Real.circleAverage ((ρ s : ℂ) • F) ζ₀ s :=
      Real.circleAverage_congr_sphere fun w hw ↦ by
        simp only [Gint, Pi.smul_apply, hpk_sph w hw, smul_eq_mul]
    rw [hcongr, Real.circleAverage_smul, (hF_diff.diffContOnCl_ball hsub).circleAverage]
    simp only [F, hh₀, neg_zero, Complex.exp_zero, mul_one, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc]; push_cast; ring
  rw [intervalIntegral.integral_congr hcircle, intervalIntegral.integral_smul_const]
  have hreal : (∫ s in (0 : ℝ)..1, (2 * Real.pi * s * ρ s : ℝ)) = 1 := by
    have hpi_int : IntegrableOn peakKernel (ball (0 : ℂ) 1) :=
      (hpk_cd.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hpolar := BOC.setIntegral_ball_eq_intervalIntegral_circleAverage (0 : ℂ)
      zero_le_one hpi_int
    have hpk_1 : ∫ w in ball (0 : ℂ) 1, peakKernel w = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw ↦ by
        rw [mem_ball, dist_zero_right, not_lt] at hw; exact hpk_supp w (by linarith))]
      exact hpk_int
    have hc_real : ∀ s ∈ uIcc (0 : ℝ) 1,
        (2 * Real.pi * s) • Real.circleAverage peakKernel (0 : ℂ) s = 2 * Real.pi * s * ρ s :=
      fun s hs ↦ by
        have h1 : Real.circleAverage peakKernel (0 : ℂ) s =
            Real.circleAverage (fun _ ↦ ρ s) (0 : ℂ) s :=
          Real.circleAverage_congr_sphere fun w hw ↦ by
            rw [mem_sphere, dist_zero_right] at hw; rw [uIcc_of_le zero_le_one] at hs
            simp only [peakKernel, BOC.kernel, ρ]; rw [hw, abs_of_nonneg hs.1]
        rw [h1, Real.circleAverage_const, smul_eq_mul]
    rw [hpk_1, intervalIntegral.integral_congr hc_real] at hpolar; exact hpolar.symm
  rw [hreal, one_smul]

private lemma lintegral_ball_sq_mul_exp_le {φ : ℂ → ℝ} {ζ₀ : ℂ} {M B : ℝ}
    {F : ℂ → ℂ} (hsupp : ∀ w ∉ ball ζ₀ 1, F w = 0)
    (hbd : ∀ w ∈ ball ζ₀ 1, ‖F w‖ ^ 2 * Real.exp (-2 * φ w) ≤
      B ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) :
    ∫⁻ w, ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (Real.pi * B ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) := by
  have hsupp' : Function.support
      (fun w ↦ ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w))) ⊆ ball ζ₀ 1 := fun w hw ↦ by
    by_contra hnw; exact hw (by simp [hsupp w hnw])
  rw [← setLIntegral_eq_of_support_subset hsupp']
  calc ∫⁻ w in ball ζ₀ 1, ENNReal.ofReal (‖F w‖ ^ 2 * Real.exp (-2 * φ w))
      ≤ ∫⁻ _ in ball ζ₀ 1,
          ENNReal.ofReal (B ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) :=
        setLIntegral_mono' measurableSet_ball fun w hw ↦ ENNReal.ofReal_le_ofReal (hbd w hw)
    _ = ENNReal.ofReal (Real.pi * B ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) := by
        rw [setLIntegral_const, BOC.volume_ball_complex ζ₀ zero_le_one, one_pow, mul_one,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma theoremB_contDiff (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K ∧
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) := by
  obtain ⟨C_DB, ε, hC_DB, hε, hDB⟩ := delin_berndtsson_decay_aux m M 1 hm hmM one_pos
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_local_pointwise_bound M 1 (hm.trans_le hmM) one_pos le_rfl
  obtain ⟨hpk_cd, hpk_nn, hpk_supp, _, B₀, B₁, hB₀, _, hB₀_le, hB₁_le⟩ := peakKernel_props
  set A₁ : ℝ := Real.pi * B₀ ^ 2 * Real.exp (384 * M)
  set A₂ : ℝ := Real.pi * (B₁ + B₀ * (96 * M)) ^ 2 * Real.exp (384 * M)
  set C_B : ℝ := C_pt * Real.exp (2 * ε) * (Real.sqrt A₁ + Real.sqrt (C_DB * A₂))
  have hA₁ : 0 < A₁ := by positivity
  have hC_B : 0 < C_B := mul_pos (mul_pos hC_pt (Real.exp_pos _))
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hA₁) (Real.sqrt_nonneg _))
  refine ⟨C_B, ε, hC_B, hε, fun φ hφ hφ_lap ↦ ?_⟩
  have hbw := isBoundedLapWeight_of_contDiff hφ hm hmM hφ_lap
  obtain ⟨K, hK⟩ := exists_isBergmanKernel hbw
  refine ⟨K, hK, fun z ζ₀ ↦ ?_⟩
  have hM_lap : ∀ w ∈ ball ζ₀ 3, |paperLap φ w| ≤ M := fun w _ ↦
    abs_le.mpr ⟨by linarith [(hφ_lap w).1, hm], (hφ_lap w).2⟩
  obtain ⟨h, hh, hh₀, hh_val, hh_grad⟩ := exists_local_holo_approx_deriv (φ := φ) (a := ζ₀)
    (R := 2) (R' := 3) (M := M) (by norm_num) (by norm_num) hφ.contDiffOn hM_lap
  have hh_val' : ∀ w ∈ ball ζ₀ 2, |φ w - φ ζ₀ - (h w).re| ≤ 192 * M := fun w hw ↦ by
    simpa only [show (32 : ℝ) * M * 2 * 3 = 192 * M by ring] using hh_val w hw
  have hh_grad' : ∀ w ∈ ball ζ₀ 2, ‖fderiv ℝ (fun u ↦ φ u - (h u).re) w‖ ≤ 48 * M := fun w hw ↦ by
    simpa only [show (16 : ℝ) * M * 3 = 48 * M by ring] using hh_grad w hw
  let G : ℂ → ℂ := fun w ↦
    (peakKernel (w - ζ₀) : ℂ) * Complex.exp (2 * (φ w : ℂ) - conj (h w))
  have hG_supp : ∀ w ∉ ball ζ₀ (1 / 2), G w = 0 := fun w hw ↦ by
    simp [G, hpk_supp (w - ζ₀) (by simpa [mem_ball, dist_eq_norm] using hw)]
  have hG_tsupp : tsupport G ⊆ closedBall ζ₀ (1 / 2) :=
    closure_minimal (fun w hw ↦ by_contra fun hmem ↦
      hw (hG_supp w (fun hb ↦ hmem (ball_subset_closedBall hb)))) isClosed_closedBall
  have hG_cd : ContDiff ℝ 2 G := by
    have h1 : ContDiffOn ℝ 2 (fun w ↦ (peakKernel (w - ζ₀) : ℂ)) (ball ζ₀ 2) :=
      ((Complex.ofRealCLM.contDiff.comp (hpk_cd.comp (contDiff_id.sub contDiff_const))).of_le
        (by norm_num)).contDiffOn
    have hhh : ContDiffOn ℝ 2 h (ball ζ₀ 2) := (hh.contDiffOn isOpen_ball).restrict_scalars ℝ
    have hcφ : ContDiffOn ℝ 2 (fun w ↦ 2 * (φ w : ℂ)) (ball ζ₀ 2) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).contDiffOn
    exact BOC.contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball
      (h1.mul (hcφ.sub (Complex.conjCLE.contDiff.comp_contDiffOn hhh)).cexp)
      (hG_tsupp.trans (closedBall_subset_ball (by norm_num)))
  have hg_cd : ContDiff ℝ 1 (dbar G) := by
    rw [show dbar G = BOC.dbar G from rfl]; exact BOC.contDiff_dbar hG_cd
  have hg_supp : ∀ w ∉ ball ζ₀ 1, dbar G w = 0 := fun w hw ↦
    BOC.dbar_eq_zero_of_notMem_tsupport fun ht ↦
      hw (closedBall_subset_ball (by norm_num) (hG_tsupp ht))
  have hexp_sq : ∀ w ∈ ball ζ₀ 1,
      Real.exp (2 * φ w - (h w).re) ^ 2 * Real.exp (-2 * φ w) ≤
        Real.exp (384 * M) * Real.exp (2 * φ ζ₀) := fun w hw ↦ by
    have hval := (abs_le.mp (hh_val' w (ball_subset_ball (by norm_num) hw))).2
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hnorm_exp : ∀ w : ℂ, ‖Complex.exp (2 * (φ w : ℂ) - conj (h w))‖ =
      Real.exp (2 * φ w - (h w).re) := fun w ↦ by
    rw [Complex.norm_exp, sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
      mul_zero, sub_zero, conj_re]
  have hG_int : ∫⁻ w, ENNReal.ofReal (‖G w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (A₁ * Real.exp (2 * φ ζ₀)) := by
    refine (lintegral_ball_sq_mul_exp_le (M := M) (B := B₀)
        (fun w hw ↦ hG_supp w (fun hb ↦ hw (ball_subset_ball (by norm_num) hb)))
        fun w hw ↦ ?_).trans_eq (congrArg ENNReal.ofReal (by simp only [A₁]))
    rw [show ‖G w‖ = ‖(peakKernel (w - ζ₀) : ℂ)‖ *
        ‖Complex.exp (2 * (φ w : ℂ) - conj (h w))‖ from norm_mul _ _, hnorm_exp, mul_pow,
      mul_assoc, Complex.norm_real, Real.norm_of_nonneg (hpk_nn _)]
    have hp2 := pow_le_pow_left₀ (hpk_nn _) (hB₀_le (w - ζ₀)) 2
    calc peakKernel (w - ζ₀) ^ 2 * (Real.exp (2 * φ w - (h w).re) ^ 2 * Real.exp (-2 * φ w))
        ≤ B₀ ^ 2 * (Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) :=
          mul_le_mul hp2 (hexp_sq w hw) (by positivity) (by positivity)
      _ = B₀ ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀) := by ring
  have hg_int : ∫⁻ w, ENNReal.ofReal (‖dbar G w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (A₂ * Real.exp (2 * φ ζ₀)) := by
    refine (lintegral_ball_sq_mul_exp_le (M := M) (B := B₁ + B₀ * (96 * M)) hg_supp
        fun w hw ↦ ?_).trans_eq (congrArg ENNReal.ofReal (by simp only [A₂]))
    have hw2 : w ∈ ball ζ₀ 2 := ball_subset_ball (by norm_num) hw
    have hpkR : DifferentiableAt ℝ (fun u ↦ (peakKernel (u - ζ₀) : ℂ)) w :=
      ((Complex.ofRealCLM.contDiff.comp (hpk_cd.comp
        (contDiff_id.sub contDiff_const))).differentiable (by simp)) w
    have hhR : DifferentiableAt ℝ h w :=
      (hh.differentiableAt (isOpen_ball.mem_nhds hw2)).restrictScalars ℝ
    have hφR : DifferentiableAt ℝ φ w := (hφ.differentiable (by simp)) w
    have hexp_argR : DifferentiableAt ℝ (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w :=
      ((ofRealCLM.differentiableAt.comp w hφR).const_mul 2).sub (BOC.differentiableAt_conj hhR)
    have hdbar_G : dbar G w = (dbar (BOC.cplx peakKernel) (w - ζ₀) +
        (peakKernel (w - ζ₀) : ℂ) * dbar (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w) *
        Complex.exp (2 * (φ w : ℂ) - conj (h w)) := by
      rw [dbar_eq_boc_dbar, show G = fun u ↦ (peakKernel (u - ζ₀) : ℂ) *
          Complex.exp (2 * (φ u : ℂ) - conj (h u)) from rfl,
        BOC.dbar_mul hpkR hexp_argR.cexp, BOC.dbar_cexp hexp_argR, ← dbar_eq_boc_dbar,
        ← dbar_eq_boc_dbar, show dbar (fun u ↦ (peakKernel (u - ζ₀) : ℂ)) w =
          BOC.dbar (fun u ↦ BOC.cplx peakKernel (u - ζ₀)) w from rfl,
        BOC.dbar_comp_sub (BOC.cplx peakKernel) ζ₀ w,
        show BOC.dbar (BOC.cplx peakKernel) (w - ζ₀) =
          dbar (BOC.cplx peakKernel) (w - ζ₀) from rfl]
      ring
    have hdbar_arg : ‖dbar (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w‖ ≤ 96 * M := by
      rw [dbar_two_cplx_sub_conj_holo isOpen_ball hw2 hφR hh, norm_mul,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc 2 * ‖dbar (BOC.cplx (fun u ↦ φ u - (h u).re)) w‖
          ≤ 2 * ‖fderiv ℝ (fun u ↦ φ u - (h u).re) w‖ := by gcongr; exact dbar_cplx_norm_le
        _ ≤ 2 * (48 * M) := by gcongr; exact hh_grad' w hw2
        _ = 96 * M := by ring
    have hfac_norm : ‖dbar (BOC.cplx peakKernel) (w - ζ₀) +
        (peakKernel (w - ζ₀) : ℂ) * dbar (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w‖ ≤
        B₁ + B₀ * (96 * M) := by
      refine (norm_add_le _ _).trans (add_le_add (hB₁_le _) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpk_nn _)]
      exact mul_le_mul (hB₀_le _) hdbar_arg (norm_nonneg _) hB₀.le
    rw [hdbar_G, norm_mul, hnorm_exp, mul_pow, mul_assoc]
    have hpow2 := pow_le_pow_left₀ (norm_nonneg _) hfac_norm 2
    calc ‖dbar (BOC.cplx peakKernel) (w - ζ₀) +
            (peakKernel (w - ζ₀) : ℂ) * dbar (fun u ↦ 2 * (φ u : ℂ) - conj (h u)) w‖ ^ 2 *
            (Real.exp (2 * φ w - (h w).re) ^ 2 * Real.exp (-2 * φ w))
        ≤ (B₁ + B₀ * (96 * M)) ^ 2 * (Real.exp (384 * M) * Real.exp (2 * φ ζ₀)) :=
          mul_le_mul hpow2 (hexp_sq w hw) (by positivity) (by positivity)
      _ = (B₁ + B₀ * (96 * M)) ^ 2 * Real.exp (384 * M) * Real.exp (2 * φ ζ₀) := by ring
  obtain ⟨u, hu_sol, hu_orth, hu_decay⟩ := hDB φ hφ hφ_lap ζ₀ (dbar G)
    hg_cd.continuous.aestronglyMeasurable hg_supp (hg_int.trans_lt ENNReal.ofReal_lt_top)
  have hu_decay' : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w ζ₀)) ≤
      ENNReal.ofReal (C_DB * A₂ * Real.exp (2 * φ ζ₀)) := by
    refine hu_decay.trans ?_
    calc ENNReal.ofReal C_DB * ∫⁻ w, ENNReal.ofReal (‖dbar G w‖ ^ 2 * Real.exp (-2 * φ w))
        ≤ ENNReal.ofReal C_DB * ENNReal.ofReal (A₂ * Real.exp (2 * φ ζ₀)) := by gcongr
      _ = ENNReal.ofReal (C_DB * A₂ * Real.exp (2 * φ ζ₀)) := by
          rw [← ENNReal.ofReal_mul hC_DB.le]; congr 1; ring
  have hu_int : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (C_DB * A₂ * Real.exp (2 * φ ζ₀)) := by
    refine (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_).trans hu_decay'
    have hexp : Real.exp (-2 * φ w) ≤ Real.exp (-2 * φ w + 2 * ε * dist w ζ₀) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg hε.le (dist_nonneg : 0 ≤ dist w ζ₀)])
    gcongr
  have hG_sol : IsWeakDbarSol univ G (dbar G) :=
    (isWeakDbarSol_iff_boc _ _ _).mpr
      (BOC.isWeakDbarSol_of_contDiffOn isOpen_univ (hG_cd.of_le (by norm_num)).contDiffOn)
  have hGu_sol : BOC.IsWeakDbarSol univ (G - u) 0 := by
    simpa only [sub_self] using BOC.IsWeakDbarSol.sub
      ((isWeakDbarSol_iff_boc _ _ _).mp hG_sol) ((isWeakDbarSol_iff_boc _ _ _).mp hu_sol)
  obtain ⟨H, hH_diff, hH_ae⟩ := BOC.IsWeakDbarSol.exists_holomorphic isOpen_univ hGu_sol
  rw [Measure.restrict_univ] at hH_ae
  have hH_diff' : Differentiable ℂ H := differentiableOn_univ.mp hH_diff
  have hu_meas : AEStronglyMeasurable u volume :=
    hu_sol.1.aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
  have hu_lp := (memLp_two_mul_exp_iff hφ.continuous hu_meas).mpr
    (hu_int.trans_lt ENNReal.ofReal_lt_top)
  have hH_lp_hae : (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume]
      (fun w ↦ G w * (Real.exp (-φ w) : ℂ)) - (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) := by
    filter_upwards [hH_ae] with w hw; simp only [Pi.sub_apply] at hw ⊢; rw [← hw]; ring
  have hG_norm : eLpNorm (fun w ↦ G w * (Real.exp (-φ w) : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt A₁ * Real.exp (φ ζ₀)) := by
    refine (eLpNorm_two_le_sqrt_of_lintegral hφ.continuous hG_cd.continuous.aestronglyMeasurable
      (by positivity) hG_int).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [Real.sqrt_mul hA₁.le, sqrt_exp_two]
  have hu_norm : eLpNorm (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (C_DB * A₂) * Real.exp (φ ζ₀)) := by
    refine (eLpNorm_two_le_sqrt_of_lintegral hφ.continuous hu_meas (by positivity)
      hu_int).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [Real.sqrt_mul (by positivity), sqrt_exp_two]
  have hH_norm : fockNorm φ 2 H ≤
      ENNReal.ofReal ((Real.sqrt A₁ + Real.sqrt (C_DB * A₂)) * Real.exp (φ ζ₀)) := by
    simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
    rw [eLpNorm_congr_ae hH_lp_hae]
    calc eLpNorm ((fun w ↦ G w * (Real.exp (-φ w) : ℂ)) -
            (fun w ↦ u w * (Real.exp (-φ w) : ℂ))) 2 volume
        ≤ eLpNorm (fun w ↦ G w * (Real.exp (-φ w) : ℂ)) 2 volume +
            eLpNorm (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 volume := eLpNorm_sub_le one_le_two
      _ ≤ ENNReal.ofReal (Real.sqrt A₁ * Real.exp (φ ζ₀)) +
            ENNReal.ofReal (Real.sqrt (C_DB * A₂) * Real.exp (φ ζ₀)) := add_le_add hG_norm hu_norm
      _ = ENNReal.ofReal ((Real.sqrt A₁ + Real.sqrt (C_DB * A₂)) * Real.exp (φ ζ₀)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hH_mem : MemFock φ 2 H := ⟨hH_diff', hH_norm.trans_lt ENNReal.ofReal_lt_top⟩
  have hH_rep : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      ∫ w, f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ) = f ζ₀ := fun f hf ↦ by
    have hf_lp := fockRep_memLp hφ.continuous hf
    have hi_G : Integrable (fun w ↦ f w * conj (G w) * (Real.exp (-2 * φ w) : ℂ)) :=
      ((hf.1.continuous.mul (Complex.conjCLE.continuous.comp hG_cd.continuous)).mul
        (Complex.continuous_ofReal.comp
          (hφ.continuous.const_mul (-2)).rexp)).integrable_of_hasCompactSupport
        (((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ζ₀ (1 / 2))
          fun w hw ↦ hG_tsupp (subset_tsupport G hw)).comp_left
          Complex.conjCLE.map_zero).mul_left.mul_right)
    have hi_u : Integrable (fun w ↦ f w * conj (u w) * (Real.exp (-2 * φ w) : ℂ)) := by
      have hu_conj_lp : MemLp (fun w ↦ conj (u w) * (Real.exp (-φ w) : ℂ)) 2 volume := by
        have h1 : AEStronglyMeasurable (fun w ↦ conj (u w) * (Real.exp (-φ w) : ℂ)) volume :=
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable hu_meas).mul
            (Complex.continuous_ofReal.comp hφ.continuous.neg.rexp).aestronglyMeasurable
        exact (eLpNorm_mono h1 fun w ↦ by simp).trans_lt hu_lp
      exact (hf_lp.integrable_mul hu_conj_lp).congr (.of_forall fun w ↦ by
        dsimp only [Pi.mul_apply]
        rw [show f w * (Real.exp (-φ w) : ℂ) * (conj (u w) * (Real.exp (-φ w) : ℂ)) =
            f w * conj (u w) * ((Real.exp (-φ w) * Real.exp (-φ w) : ℝ) : ℂ) by push_cast; ring,
          ← Real.exp_add]
        congr 3; ring)
    have hconj_H : (fun w ↦ f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ)) =ᵐ[volume]
        (fun w ↦ f w * conj (G w) * (Real.exp (-2 * φ w) : ℂ) -
          f w * conj (u w) * (Real.exp (-2 * φ w) : ℂ)) := by
      filter_upwards [hH_ae] with w hw; simp only [Pi.sub_apply] at hw; rw [← hw, map_sub]; ring
    have hu_orth' : ∫ w, f w * conj (u w) * (Real.exp (-2 * φ w) : ℂ) = 0 := by
      have h0 := congrArg conj (hu_orth f hf)
      rw [← integral_conj] at h0
      simp only [map_zero, map_mul, conj_conj, Complex.conj_ofReal] at h0
      rw [← h0]; exact integral_congr_ae (.of_forall fun w ↦ by ring)
    have hG_rep : ∫ w, f w * conj (G w) * (Real.exp (-2 * φ w) : ℂ) = f ζ₀ := by
      have heq : (fun w ↦ f w * conj (G w) * (Real.exp (-2 * φ w) : ℂ)) =
          fun w ↦ (peakKernel (w - ζ₀) : ℂ) * (f w * Complex.exp (-h w)) := by
        ext w
        simp only [G, map_mul, Complex.conj_ofReal, map_sub, conj_conj, ← Complex.exp_conj,
          map_ofNat]
        have hex : Complex.exp (2 * (φ w : ℂ) - h w) * (Real.exp (-2 * φ w) : ℂ) =
            Complex.exp (-h w) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
        calc f w * ((peakKernel (w - ζ₀) : ℂ) * Complex.exp (2 * (φ w : ℂ) - h w)) *
              (Real.exp (-2 * φ w) : ℂ)
            = (peakKernel (w - ζ₀) : ℂ) * (f w *
                (Complex.exp (2 * (φ w : ℂ) - h w) * (Real.exp (-2 * φ w) : ℂ))) := by ring
          _ = (peakKernel (w - ζ₀) : ℂ) * (f w * Complex.exp (-h w)) := by rw [hex]
      rw [heq]; exact local_reproducing_integral hf.1 hh hh₀
    rw [integral_congr_ae hconj_H, integral_sub hi_G hi_u, hG_rep, hu_orth', sub_zero]
  have hH_eq_K : H = fun w ↦ K w ζ₀ := by
    refine memFock_eq_of_rep_eq hφ.continuous hH_mem (hK.1 ζ₀) fun f hf ↦ ?_
    rw [hH_rep f hf, hK.2.2 f hf ζ₀]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [hK.2.1 ζ₀ w]; ring
  rw [← congrFun hH_eq_K z]
  by_cases hdist : dist z ζ₀ < 2
  · have h1 := hpt φ _ m hbw 2 one_le_two ENNReal.ofNat_ne_top z H hH_diff'.differentiableOn
    have h2 : eLpNorm (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) 2 (volume.restrict (ball z 1)) ≤
        fockNorm φ 2 H := by
      simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have h3 : ENNReal.ofReal (‖H z‖ * Real.exp (-φ z)) ≤
        ENNReal.ofReal (C_pt * (Real.sqrt A₁ + Real.sqrt (C_DB * A₂)) * Real.exp (φ ζ₀)) := by
      calc ENNReal.ofReal (‖H z‖ * Real.exp (-φ z))
          ≤ ENNReal.ofReal C_pt * fockNorm φ 2 H := h1.trans (mul_le_mul_of_nonneg_left h2 bot_le)
        _ ≤ ENNReal.ofReal C_pt *
              ENNReal.ofReal ((Real.sqrt A₁ + Real.sqrt (C_DB * A₂)) * Real.exp (φ ζ₀)) :=
            mul_le_mul_of_nonneg_left hH_norm bot_le
        _ = ENNReal.ofReal (C_pt * (Real.sqrt A₁ + Real.sqrt (C_DB * A₂)) * Real.exp (φ ζ₀)) := by
            rw [← ENNReal.ofReal_mul hC_pt.le]; congr 1; ring
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have hexp_dist : 1 ≤ Real.exp (2 * ε) * Real.exp (-ε * dist z ζ₀) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [hε.le, hdist]
    calc ‖H z‖ = (‖H z‖ * Real.exp (-φ z)) * Real.exp (φ z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (C_pt * (Real.sqrt A₁ + Real.sqrt (C_DB * A₂)) * Real.exp (φ ζ₀)) * Real.exp (φ z) := by
          gcongr
      _ ≤ (C_pt * (Real.sqrt A₁ + Real.sqrt (C_DB * A₂)) * Real.exp (φ ζ₀)) * Real.exp (φ z) *
            (Real.exp (2 * ε) * Real.exp (-ε * dist z ζ₀)) := by
          nth_rw 1 [← mul_one (_ * Real.exp (φ z))]; gcongr
      _ = C_B * Real.exp (φ z + φ ζ₀ - ε * dist z ζ₀) := by
          simp only [C_B, sub_eq_add_neg, neg_mul, Real.exp_add]; ring
  · rw [not_lt] at hdist
    have hdisj : ∀ w ∈ ball z 1, G w = 0 := fun w hw ↦
      hG_supp w (by rw [mem_ball] at hw ⊢; linarith [dist_triangle z w ζ₀, dist_comm z w])
    have hae_ball : (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) =ᵐ[volume.restrict (ball z 1)]
        fun w ↦ -u w * (Real.exp (-φ w) : ℂ) := by
      filter_upwards [ae_restrict_of_ae hH_ae, ae_restrict_mem measurableSet_ball] with w hw hwb
      simp only [Pi.sub_apply, hdisj w hwb, zero_sub] at hw; rw [← hw]
    have hm_H : AEStronglyMeasurable (fun w ↦ H w * (Real.exp (-φ w) : ℂ))
        (volume.restrict (ball z 1)) :=
      (hH_diff'.continuous.mul
        (Complex.continuous_ofReal.comp hφ.continuous.neg.rexp)).aestronglyMeasurable
    have hsq_le : ∫⁻ w in ball z 1, ‖H w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (Real.exp (2 * ε - 2 * ε * dist z ζ₀) *
          (C_DB * A₂ * Real.exp (2 * φ ζ₀))) := by
      have hcongr : ∫⁻ w in ball z 1, ‖H w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ) =
          ∫⁻ w in ball z 1, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w)) := by
        refine lintegral_congr_ae ?_; filter_upwards [hae_ball] with w hw
        rw [show ‖H w * (Real.exp (-φ w) : ℂ)‖ₑ = ‖-u w * (Real.exp (-φ w) : ℂ)‖ₑ by rw [hw]]
        simpa using eNorm_mul_exp_sq (u := fun x ↦ -u x) (φ := φ) w
      rw [hcongr]
      calc ∫⁻ w in ball z 1, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w))
          ≤ ∫⁻ w in ball z 1, ENNReal.ofReal (Real.exp (2 * ε - 2 * ε * dist z ζ₀)) *
              ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w ζ₀)) := by
            refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mem_ball] at hw
            have hdist_w : dist z ζ₀ - 1 ≤ dist w ζ₀ := by
              linarith [dist_triangle z w ζ₀, dist_comm z w]
            have hexp : Real.exp (-2 * φ w) ≤ Real.exp (2 * ε - 2 * ε * dist z ζ₀) *
                Real.exp (-2 * φ w + 2 * ε * dist w ζ₀) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hε.le])
            calc ‖u w‖ ^ 2 * Real.exp (-2 * φ w)
                ≤ ‖u w‖ ^ 2 * (Real.exp (2 * ε - 2 * ε * dist z ζ₀) *
                    Real.exp (-2 * φ w + 2 * ε * dist w ζ₀)) := by gcongr
              _ = _ := by ring
        _ = ENNReal.ofReal (Real.exp (2 * ε - 2 * ε * dist z ζ₀)) *
              ∫⁻ w in ball z 1,
                ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε * dist w ζ₀)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.exp (2 * ε - 2 * ε * dist z ζ₀) *
              (C_DB * A₂ * Real.exp (2 * φ ζ₀))) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            gcongr; exact (lintegral_mono_set (subset_univ _)).trans
              ((setLIntegral_univ _).le.trans hu_decay')
    have hnorm_le : eLpNorm (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) 2
        (volume.restrict (ball z 1)) ≤ ENNReal.ofReal
          (Real.exp (ε - ε * dist z ζ₀) * Real.sqrt (C_DB * A₂) * Real.exp (φ ζ₀)) := by
      refine (l2_norm_le_sqrt_of_sq_le hm_H (by positivity) hsq_le).trans_eq
        (congrArg ENNReal.ofReal ?_)
      have hsq1 : Real.sqrt (Real.exp (2 * ε - 2 * ε * dist z ζ₀)) =
          Real.exp (ε - ε * dist z ζ₀) := by
        rw [show 2 * ε - 2 * ε * dist z ζ₀ = (ε - ε * dist z ζ₀) + (ε - ε * dist z ζ₀) by ring,
          Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
      rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul (by positivity), hsq1, sqrt_exp_two]
      ring
    have h3 : ENNReal.ofReal (‖H z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal
        (C_pt * Real.exp (ε - ε * dist z ζ₀) * Real.sqrt (C_DB * A₂) * Real.exp (φ ζ₀)) := by
      calc ENNReal.ofReal (‖H z‖ * Real.exp (-φ z))
          ≤ ENNReal.ofReal C_pt * eLpNorm (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) 2
              (volume.restrict (ball z 1)) :=
            hpt φ _ m hbw 2 one_le_two ENNReal.ofNat_ne_top z H hH_diff'.differentiableOn
        _ ≤ ENNReal.ofReal C_pt * ENNReal.ofReal
              (Real.exp (ε - ε * dist z ζ₀) * Real.sqrt (C_DB * A₂) * Real.exp (φ ζ₀)) :=
            mul_le_mul_of_nonneg_left hnorm_le bot_le
        _ = ENNReal.ofReal (C_pt * Real.exp (ε - ε * dist z ζ₀) *
              Real.sqrt (C_DB * A₂) * Real.exp (φ ζ₀)) := by
            rw [← ENNReal.ofReal_mul hC_pt.le]; congr 1; ring
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have hC_sub : C_pt * Real.exp ε * Real.sqrt (C_DB * A₂) ≤ C_B := by
      simp only [C_B]
      have h1_exp : Real.exp ε ≤ Real.exp (2 * ε) := Real.exp_le_exp.mpr (by linarith)
      have hsqA₁ : 0 ≤ Real.sqrt A₁ := Real.sqrt_nonneg _
      have hsqA₂ : Real.sqrt (C_DB * A₂) ≤ Real.sqrt A₁ + Real.sqrt (C_DB * A₂) := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1_exp hC_pt.le) hsqA₂ (Real.sqrt_nonneg _)
        (by positivity)
    calc ‖H z‖ = (‖H z‖ * Real.exp (-φ z)) * Real.exp (φ z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (C_pt * Real.exp (ε - ε * dist z ζ₀) * Real.sqrt (C_DB * A₂) * Real.exp (φ ζ₀)) *
            Real.exp (φ z) := by gcongr
      _ = (C_pt * Real.exp ε * Real.sqrt (C_DB * A₂)) *
            Real.exp (φ z + φ ζ₀ - ε * dist z ζ₀) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ C_B * Real.exp (φ z + φ ζ₀ - ε * dist z ζ₀) := by gcongr

/-! ### Theorem B for general `IsBoundedLapWeight` -/

/-- Auxiliary version of Theorem B (`BD.theoremB`). -/
theorem theoremB_aux (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∃ K : ℂ → ℂ → ℂ, IsBergmanKernel φ K ∧
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) := by
  obtain ⟨C_B, ε, hC_B, hε, hcont⟩ := theoremB_contDiff m M hm hmM
  refine ⟨C_B, ε, hC_B, hε, fun φ μ hφ ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_isBergmanKernel hφ
  refine ⟨K, hK, fun z₀ ζ ↦ ?_⟩
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hex : ∀ n, ∃ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ w, m ≤ paperLap ψ w ∧ paperLap ψ w ≤ M) ∧
      (∀ w, 0 ≤ ψ w - φ w ∧ ψ w - φ w ≤ M * δ n ^ 2) := fun n ↦ by
    obtain ⟨ψ, h1, h2, _, h3, _, _⟩ := exists_smooth_mollification hφ (by positivity : 0 < δ n)
    exact ⟨ψ, h1, h2, h3⟩
  choose ψ hψ_cd hψ_lap hψ_sub using hex
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hψ_unif : TendstoLocallyUniformly ψ φ atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro S _; rw [Metric.tendstoUniformlyOn_iff]; intro r hr
    have hlim : Tendsto (fun n ↦ M * δ n ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hδ0.pow 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hr))
    refine eventually_atTop.mpr ⟨N, fun n hn w _ ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hψ_sub n w).1]
    exact (hψ_sub n w).2.trans_lt (hN n hn)
  have hKn_ex : ∀ n, ∃ K_n : ℂ → ℂ → ℂ, IsBergmanKernel (ψ n) K_n ∧
      ∀ z w : ℂ, ‖K_n z w‖ ≤ C_B * Real.exp (ψ n z + ψ n w - ε * dist z w) := fun n ↦
    hcont (ψ n) ((hψ_cd n).of_le (by norm_num)) (hψ_lap n)
  choose Kn hKn hKn_bd using hKn_ex
  have hδ_le1 : ∀ n, δ n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity)
  have hM_sub : ∀ n w, |ψ n w - φ w| ≤ M := fun n w ↦ by
    rw [abs_of_nonneg (hψ_sub n w).1]
    have hsq : δ n ^ 2 ≤ 1 := by nlinarith [hδ_le1 n, show (0 : ℝ) ≤ δ n by positivity]
    exact (hψ_sub n w).2.trans (mul_le_of_le_one_right (hm.trans_le hmM).le hsq)
  have hKn_unif_bd : ∀ n z, ‖Kn n z ζ‖ ≤ (C_B * Real.exp (φ ζ + M)) * Real.exp (ψ n z) := by
    intro n z
    have h1 : ψ n ζ ≤ φ ζ + M := by linarith [(abs_le.mp (hM_sub n ζ)).2]
    have h2 : ψ n z + ψ n ζ - ε * dist z ζ ≤ ψ n z + (φ ζ + M) := by
      linarith [mul_nonneg hε.le (dist_nonneg : 0 ≤ dist z ζ)]
    calc ‖Kn n z ζ‖ ≤ C_B * Real.exp (ψ n z + ψ n ζ - ε * dist z ζ) := hKn_bd n z ζ
      _ ≤ C_B * Real.exp (ψ n z + (φ ζ + M)) := by gcongr
      _ = (C_B * Real.exp (φ ζ + M)) * Real.exp (ψ n z) := by rw [Real.exp_add]; ring
  obtain ⟨σ, H, hσ_mono, hH_diff, hH_loc, _⟩ := exists_subseq_tendstoLocallyUniformly_fock
    hψ_unif hφ.subharmonic.continuous (fun n ↦ ((hKn n).1 ζ).1) hKn_unif_bd
  have hH_bd : ∀ z, ‖H z‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ) := fun z ↦ by
    have h_lhs : Tendsto (fun j ↦ ‖Kn (σ j) z ζ‖) atTop (𝓝 ‖H z‖) :=
      (hH_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).norm
    have h_rhs : Tendsto (fun j ↦ C_B * Real.exp (ψ (σ j) z + ψ (σ j) ζ - ε * dist z ζ))
        atTop (𝓝 (C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))) := by
      have hz := (hψ_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).comp
        hσ_mono.tendsto_atTop
      have hζ := (hψ_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ ζ)).comp
        hσ_mono.tendsto_atTop
      exact tendsto_const_nhds.mul ((hz.add hζ).sub_const _).rexp
    exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun j ↦ hKn_bd (σ j) z ζ)
  have hH_mem : MemFock φ 2 H := by
    refine ⟨hH_diff, ?_⟩
    simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
    have hlt : eLpNorm (fun w ↦ H w * (Real.exp (-φ w) : ℂ)) 2 volume ^ 2 < ∞ := by
      rw [eLpNorm_two_sq_eq_lintegral hφ.subharmonic.continuous
        hH_diff.continuous.aestronglyMeasurable]
      calc ∫⁻ w, ENNReal.ofReal (‖H w‖ ^ 2 * Real.exp (-2 * φ w))
          ≤ ∫⁻ w, ENNReal.ofReal (C_B ^ 2 * Real.exp (2 * φ ζ)) *
              ENNReal.ofReal (Real.exp (-(2 * ε) * dist w ζ)) := by
            refine lintegral_mono fun w ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hH_bd w) 2
            calc ‖H w‖ ^ 2 * Real.exp (-2 * φ w)
                ≤ (C_B * Real.exp (φ w + φ ζ - ε * dist w ζ)) ^ 2 * Real.exp (-2 * φ w) := by
                  gcongr
              _ = C_B ^ 2 * (Real.exp (φ w + φ ζ - ε * dist w ζ) *
                    Real.exp (φ w + φ ζ - ε * dist w ζ) * Real.exp (-2 * φ w)) := by ring
              _ = C_B ^ 2 * Real.exp (2 * φ ζ) * Real.exp (-(2 * ε) * dist w ζ) := by
                  rw [← Real.exp_add, ← Real.exp_add, mul_assoc (C_B ^ 2), ← Real.exp_add]
                  congr 2; ring
        _ = ENNReal.ofReal (C_B ^ 2 * Real.exp (2 * φ ζ)) *
              ∫⁻ w, ENNReal.ofReal (Real.exp (-(2 * ε) * dist w ζ)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ∞ := by
            rw [lintegral_exp_neg_mul_dist ζ (by positivity)]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hlt; exact lt_irrefl ∞ hlt
  have hH_rep : ∀ f : ℂ → ℂ, MemFock φ 2 f →
      ∫ w, f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ) = f ζ := fun f hf ↦ by
    obtain ⟨C_f, hC_f, hpt_f⟩ := lemma1_pointwise M (hm.trans_le hmM)
    have hf_inf : ∀ w, ‖f w‖ * Real.exp (-φ w) ≤ C_f * (fockNorm φ 2 f).toReal := fun w ↦ by
      have h1 := hpt_f φ μ m hφ 2 one_le_two f hf w
      rwa [← ENNReal.ofReal_toReal hf.2.ne, ← ENNReal.ofReal_mul hC_f.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    set B_f : ℝ := C_f * (fockNorm φ 2 f).toReal
    set bound : ℂ → ℝ := fun w ↦ C_B * Real.exp (φ ζ + M) * B_f * Real.exp (-ε * dist w ζ)
    have hbound_int : Integrable bound := by
      have h1 : ∫⁻ w, ENNReal.ofReal (Real.exp (-ε * dist w ζ)) < ∞ := by
        rw [lintegral_exp_neg_mul_dist ζ hε]; exact ENNReal.ofReal_lt_top
      exact (Integrable.const_mul ⟨(Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.dist continuous_const))).aestronglyMeasurable,
        by simpa [hasFiniteIntegral_iff_norm, Real.norm_of_nonneg (Real.exp_pos _).le] using h1⟩ _)
    let F : ℕ → ℂ → ℂ := fun j w ↦ f w * conj (Kn (σ j) w ζ) * (Real.exp (-2 * ψ (σ j) w) : ℂ)
    have hF_meas : ∀ j, AEStronglyMeasurable (F j) volume := fun j ↦
      ((hf.1.continuous.mul (Complex.conjCLE.continuous.comp ((hKn (σ j)).1 ζ).1.continuous)).mul
        (Complex.continuous_ofReal.comp
          ((hψ_cd (σ j)).continuous.const_mul (-2)).rexp)).aestronglyMeasurable
    have hF_dom : ∀ j, ∀ᵐ w ∂volume, ‖F j w‖ ≤ bound w := fun j ↦ ae_of_all _ fun w ↦ by
      simp only [F, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, bound]
      have h1 := hKn_bd (σ j) w ζ
      have h2 : ψ (σ j) ζ ≤ φ ζ + M := by linarith [(abs_le.mp (hM_sub (σ j) ζ)).2]
      have h3 : φ w ≤ ψ (σ j) w := by linarith [(hψ_sub (σ j) w).1]
      have hexp_eq : Real.exp (ψ (σ j) w + ψ (σ j) ζ - ε * dist w ζ) * Real.exp (-2 * ψ (σ j) w) =
          Real.exp (ψ (σ j) ζ) * Real.exp (-ψ (σ j) w) * Real.exp (-ε * dist w ζ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc ‖f w‖ * ‖Kn (σ j) w ζ‖ * Real.exp (-2 * ψ (σ j) w)
          ≤ ‖f w‖ * (C_B * Real.exp (ψ (σ j) w + ψ (σ j) ζ - ε * dist w ζ)) *
              Real.exp (-2 * ψ (σ j) w) := by gcongr
        _ = C_B * ‖f w‖ * (Real.exp (ψ (σ j) w + ψ (σ j) ζ - ε * dist w ζ) *
              Real.exp (-2 * ψ (σ j) w)) := by ring
        _ = C_B * ‖f w‖ * (Real.exp (ψ (σ j) ζ) * Real.exp (-ψ (σ j) w) *
              Real.exp (-ε * dist w ζ)) := by rw [hexp_eq]
        _ = C_B * (Real.exp (ψ (σ j) ζ) * (‖f w‖ * Real.exp (-ψ (σ j) w)) *
              Real.exp (-ε * dist w ζ)) := by ring
        _ ≤ C_B * (Real.exp (φ ζ + M) * (‖f w‖ * Real.exp (-φ w)) *
              Real.exp (-ε * dist w ζ)) := by gcongr
        _ ≤ C_B * (Real.exp (φ ζ + M) * B_f * Real.exp (-ε * dist w ζ)) := by
            gcongr; exact hf_inf w
        _ = C_B * Real.exp (φ ζ + M) * B_f * Real.exp (-ε * dist w ζ) := by ring
    have hF_lim : ∀ᵐ w ∂volume,
        Tendsto (fun j ↦ F j w) atTop (𝓝 (f w * conj (H w) * (Real.exp (-2 * φ w) : ℂ))) :=
      ae_of_all _ fun w ↦ by
        have hK_lim : Tendsto (fun j ↦ conj (Kn (σ j) w ζ)) atTop (𝓝 (conj (H w))) :=
          Complex.conjCLE.continuous.continuousAt.tendsto.comp
            (hH_loc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w))
        have hψ_lim : Tendsto (fun j ↦ (Real.exp (-2 * ψ (σ j) w) : ℂ)) atTop
            (𝓝 (Real.exp (-2 * φ w) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((tendsto_const_nhds.mul ((hψ_unif.tendstoLocallyUniformlyOn.tendsto_at
              (mem_univ w)).comp hσ_mono.tendsto_atTop)).rexp)
        exact (tendsto_const_nhds.mul hK_lim).mul hψ_lim
    have hF_int_val : ∀ j, ∫ w, F j w = f ζ := fun j ↦ by
      have hf_j : MemFock (ψ (σ j)) 2 f :=
        (memFock_iff_of_abs_sub_le (hψ_cd (σ j)).continuous.measurable
          hφ.subharmonic.continuous.measurable (hM_sub (σ j)) 2 f).mpr hf
      rw [(hKn (σ j)).2.2 f hf_j ζ]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [F, (hKn (σ j)).2.1 ζ w]; ring
    have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom hF_lim
    rw [show (fun j ↦ ∫ w, F j w) = fun _ ↦ f ζ from funext hF_int_val] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hH_eq_K : H = fun w ↦ K w ζ := by
    refine memFock_eq_of_rep_eq hφ.subharmonic.continuous hH_mem (hK.1 ζ) fun f hf ↦ ?_
    rw [hH_rep f hf, hK.2.2 f hf ζ]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [hK.2.1 ζ w]; ring
  rw [← congrFun hH_eq_K z₀]
  exact hH_bd z₀

/-- Any Bergman kernel for a bounded-Laplacian weight satisfies the Theorem B off-diagonal decay. -/
theorem bergmanKernel_decay_of_isBergmanKernel (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (K : ℂ → ℂ → ℂ), IsBergmanKernel φ K →
        ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C * Real.exp (φ z + φ ζ - ε * dist z ζ) := by
  obtain ⟨C, ε, hC, hε, hB⟩ := theoremB_aux m M hm hmM
  refine ⟨C, ε, hC, hε, fun φ μ hφ K hK z ζ ↦ ?_⟩
  obtain ⟨K₀, hK₀, hbd⟩ := hB φ μ hφ
  rw [isBergmanKernel_unique hK hK₀]
  exact hbd z ζ

/-! ### Diagonal lower bound and uniform peak functions -/

/-- Auxiliary version of `BD.bergmanKernel_diag_lower`. -/
theorem bergmanKernel_diag_lower_aux (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (K : ℂ → ℂ → ℂ), IsBergmanKernel φ K →
        ∀ z : ℂ, c * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).im = 0 := by
  let a : ℝ := 1 / m
  let b : ℝ := 2 / m
  have ha : 0 < a := by positivity
  have hab : a < b := div_lt_div_of_pos_right (by norm_num) hm
  obtain ⟨C_w, hC_w⟩ := BOC.exists_wFun_ge ha hab (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C_s, hC_s⟩ := BOC.exists_abs_sFun_le ha hab (1 / 4 : ℝ)
  let χ₀ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ₀_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ (χ₀ u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ₀.contDiff
  have hdχ₀_cont : Continuous (dbar (fun u ↦ (χ₀ u : ℂ))) := by
    rw [show dbar (fun u ↦ (χ₀ u : ℂ)) = BOC.dbar (fun u ↦ (χ₀ u : ℂ)) from rfl]
    exact (BOC.contDiff_dbar (hχ₀_cd.of_le (by norm_num))).continuous
  obtain ⟨B_dχ, hB_dχ⟩ := hdχ₀_cont.bounded_above_of_compact_support
    (BOC.hasCompactSupport_dbar (χ₀.hasCompactSupport.comp_left Complex.ofReal_zero))
  set B : ℝ := max B_dχ 0
  have hB_le : ∀ u, ‖dbar (fun v ↦ (χ₀ v : ℂ)) u‖ ≤ B := fun u ↦ (hB_dχ u).trans (le_max_left _ _)
  set A₀ : ℝ := Real.pi * B ^ 2 * Real.exp (max C_w 0 + 192 * M)
  set A : ℝ := Real.exp M * (Real.sqrt (Real.pi * Real.exp (192 * M)) + Real.sqrt (A₀ / m))
  have hA : 0 < A := mul_pos (Real.exp_pos _)
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Real.exp_pos _)))
      (Real.sqrt_nonneg _))
  refine ⟨(A ^ 2)⁻¹, by positivity, fun φ μ hφ K hK z ↦ ?_⟩
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, _, _⟩ := exists_smooth_mollification hφ one_pos
  have hψ_sub' : ∀ w, 0 ≤ ψ w - φ w ∧ ψ w - φ w ≤ M := fun w ↦ by
    simpa only [one_pow, mul_one] using hψ_sub w
  have hM_lap : ∀ w ∈ ball z 3, |BOC.lap ψ w| ≤ M := fun w _ ↦ by
    rw [← paperLap_eq_boc_lap]
    exact abs_le.mpr ⟨by linarith [(hψ_lap w).1, hm], (hψ_lap w).2⟩
  obtain ⟨G, hG_diff, hG_z, hG_val⟩ := BOC.exists_local_holo_approx (φ := ψ) (a := z)
    (R := 2) (R' := 3) (M := M) (by norm_num) (by norm_num)
    (hψ_cd.of_le (by norm_num)).contDiffOn hM_lap
  let h : ℂ → ℂ := fun w ↦ 2 * G w
  have hh_diff : DifferentiableOn ℂ h (ball z 2) := hG_diff.const_mul 2
  have hh_z : h z = 0 := by simp [h, hG_z]
  have hh_val : ∀ w ∈ ball z 2, |ψ w - ψ z - (h w).re| ≤ 96 * M := fun w hw ↦ by
    simpa only [h, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      show (16 : ℝ) * M * 2 * 3 = 96 * M by ring] using hG_val w hw
  let χc : ℂ → ℂ := fun w ↦ (χ₀ (w - z) : ℂ)
  have hχc_cd : ContDiff ℝ (⊤ : ℕ∞) χc := hχ₀_cd.comp (contDiff_id.sub contDiff_const)
  have hχc_one : ∀ w ∈ closedBall z (1 / 2), χc w = 1 := fun w hw ↦ by
    simp [χc, χ₀.one_of_mem_closedBall (by simpa [mem_closedBall, dist_eq_norm, χ₀] using hw)]
  have hχc_zero : ∀ w ∉ ball z 1, χc w = 0 := fun w hw ↦ by
    simp [χc, χ₀.zero_of_le_dist (by simpa [mem_ball, dist_eq_norm] using hw)]
  let f₀ : ℂ → ℂ := fun w ↦ χc w * Complex.exp ((ψ z : ℂ) + h w)
  have hf₀_tsupp : tsupport f₀ ⊆ closedBall z 1 :=
    closure_minimal (fun w hw ↦ by_contra fun hnw ↦ hw (by
      simp [f₀, hχc_zero w (fun hb ↦ hnw (ball_subset_closedBall hb))])) isClosed_closedBall
  have hf₀_cd : ContDiff ℝ (⊤ : ℕ∞) f₀ := by
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ Complex.exp ((ψ z : ℂ) + h w)) (ball z 2) :=
      (contDiffOn_const.add ((hh_diff.contDiffOn isOpen_ball).restrict_scalars ℝ)).cexp
    exact BOC.contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball (hχc_cd.contDiffOn.mul h2)
      (hf₀_tsupp.trans (closedBall_subset_ball (by norm_num)))
  let g : ℂ → ℂ := dbar f₀
  have hg_cd : ContDiff ℝ 1 g := by
    rw [show g = BOC.dbar f₀ from rfl]; exact BOC.contDiff_dbar (hf₀_cd.of_le (by norm_num))
  have hg_zero_ball : ∀ w ∈ ball z (1 / 2), g w = 0 := fun w hw ↦ by
    have hev : f₀ =ᶠ[𝓝 w] fun u ↦ Complex.exp ((ψ z : ℂ) + h u) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      simp [f₀, hχc_one u (ball_subset_closedBall hu)]
    have hdiff_u : DifferentiableAt ℂ (fun u ↦ Complex.exp ((ψ z : ℂ) + h u)) w :=
      ((hh_diff.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by norm_num) hw))).const_add _).cexp
    rw [show g w = BOC.dbar f₀ w from rfl, BOC.dbar_congr hev,
      BOC.dbar_eq_zero_of_differentiableAt hdiff_u]
  have hg_zero_out : ∀ w ∉ closedBall z 1, g w = 0 := fun w hw ↦
    BOC.dbar_eq_zero_of_notMem_tsupport fun ht ↦ hw (hf₀_tsupp ht)
  have hg_eq_dχ : ∀ w ∈ closedBall z 1,
      g w = dbar (fun v ↦ (χ₀ v : ℂ)) (w - z) * Complex.exp ((ψ z : ℂ) + h w) := fun w hw ↦ by
    have hχd : DifferentiableAt ℝ χc w := (hχc_cd.differentiable (by simp)) w
    have hhd : DifferentiableAt ℂ (fun u ↦ Complex.exp ((ψ z : ℂ) + h u)) w :=
      ((hh_diff.differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hw))).const_add _).cexp
    rw [show g w = BOC.dbar f₀ w from rfl, BOC.dbar_mul hχd (hhd.restrictScalars ℝ),
      BOC.dbar_eq_zero_of_differentiableAt hhd, mul_zero, add_zero,
      show χc = fun u ↦ (fun v ↦ (χ₀ v : ℂ)) (u - z) from rfl,
      BOC.dbar_comp_sub (fun v ↦ (χ₀ v : ℂ)) z w]
    rfl
  let Ω : Set ℂ := ({z}ᶜ : Set ℂ)
  let ψt : ℂ → ℝ := fun w ↦ 2 * ψ w + BOC.wFun a b (w - z)
  have hψt_cd : ContDiffOn ℝ 2 ψt Ω :=
    (contDiff_const.mul (hψ_cd.of_le (by norm_num))).contDiffOn.add
      (((BOC.contDiffOn_wFun ha hab).of_le (by norm_num)).comp
        (contDiff_id.sub contDiff_const).contDiffOn fun w hw ↦ sub_ne_zero.mpr hw)
  have hψt_lap : ∀ w ∈ Ω, m ≤ BOC.lap ψt w := fun w hw ↦ by
    have hne : w - z ≠ 0 := sub_ne_zero.mpr hw
    have h1 : ContDiffAt ℝ 2 (fun u ↦ 2 * ψ u) w :=
      (contDiff_const.mul (hψ_cd.of_le (by norm_num))).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun u ↦ BOC.wFun a b (u - z)) w :=
      (((BOC.contDiffOn_wFun ha hab).of_le (by norm_num)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hne)).comp w (contDiffAt_id.sub contDiffAt_const)
    rw [show ψt = fun u ↦ 2 * ψ u + BOC.wFun a b (u - z) from rfl,
      BOC.lap_add h1 h2, BOC.lap_const_mul 2 (hψ_cd.of_le (by norm_num)).contDiffAt,
      BOC.lap_comp_sub, BOC.lap_wFun ha hab hne, ← paperLap_eq_boc_lap]
    have hkl : Real.pi * BOC.kernel a b (w - z) ≤ m := calc
      Real.pi * BOC.kernel a b (w - z) ≤ Real.pi * (Real.pi * a)⁻¹ :=
        mul_le_mul_of_nonneg_left (BOC.kernel_le ha hab (w - z)) Real.pi_pos.le
      _ = m := by dsimp [a]; field_simp [Real.pi_pos.ne', hm.ne']
    linarith [(hψ_lap w).1, hkl]
  have hg_int : ∫⁻ w in Ω, ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-ψt w) / m) ≤
      ENNReal.ofReal (A₀ / m) := by
    calc ∫⁻ w in Ω, ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-ψt w) / m)
        ≤ ∫⁻ _ in closedBall z 1,
            ENNReal.ofReal (B ^ 2 * Real.exp (max C_w 0 + 192 * M) / m) := by
          rw [← lintegral_indicator isOpen_compl_singleton.measurableSet,
            ← lintegral_indicator measurableSet_closedBall]
          refine lintegral_mono fun w ↦ ?_
          by_cases hwΩ : w ∈ Ω
          · by_cases hwann : w ∈ closedBall z 1 \ ball z (1 / 2)
            · rw [indicator_of_mem hwΩ, indicator_of_mem hwann.1]
              refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hm.le)
              have hw2 : w ∈ ball z 2 := closedBall_subset_ball (by norm_num) hwann.1
              have hwf := hC_w (w - z) (by simpa [mem_ball, dist_eq_norm] using hwann.2)
              have hwf' : -BOC.wFun a b (w - z) ≤ max C_w 0 := by linarith [le_max_left C_w 0]
              have hval := (abs_le.mp (hh_val w hw2)).1
              have hexp_le : Real.exp (2 * ψ z + 2 * (h w).re) * Real.exp (-ψt w) ≤
                  Real.exp (max C_w 0 + 192 * M) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by simp only [ψt]; linarith)
              have hgn : ‖g w‖ ≤ B * Real.exp (ψ z + (h w).re) := by
                rw [hg_eq_dχ w hwann.1, norm_mul, Complex.norm_exp]
                simpa using mul_le_mul_of_nonneg_right (hB_le (w - z)) (Real.exp_pos _).le
              have hgsq : ‖g w‖ ^ 2 ≤ B ^ 2 * Real.exp (2 * ψ z + 2 * (h w).re) := by
                have := pow_le_pow_left₀ (norm_nonneg _) hgn 2
                rwa [mul_pow, show Real.exp (ψ z + (h w).re) ^ 2 =
                  Real.exp (2 * ψ z + 2 * (h w).re) by rw [sq, ← Real.exp_add]; congr 1; ring]
                  at this
              calc ‖g w‖ ^ 2 * Real.exp (-ψt w)
                  ≤ B ^ 2 * (Real.exp (2 * ψ z + 2 * (h w).re) * Real.exp (-ψt w)) := by
                    rw [← mul_assoc]; gcongr
                _ ≤ B ^ 2 * Real.exp (max C_w 0 + 192 * M) := by gcongr
            · rw [indicator_of_mem hwΩ]
              by_cases h1 : w ∈ closedBall z 1
              · simp [hg_zero_ball w (by_contra fun hn ↦ hwann ⟨h1, hn⟩)]
              · simp [hg_zero_out w h1]
          · rw [indicator_of_notMem hwΩ]; exact bot_le
      _ = ENNReal.ofReal (A₀ / m) := by
          rw [setLIntegral_const, Complex.volume_closedBall]
          simp only [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal,
            NNReal.coe_real_pi]
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [A₀]; ring
  obtain ⟨v, hv_bound, hv_sol⟩ := BOC.hormander isOpen_compl_singleton hψt_cd continuousOn_const
    (fun _ _ ↦ hm) hψt_lap hg_cd.continuous.aestronglyMeasurable
    (hg_int.trans_lt ENNReal.ofReal_lt_top)
  have hv_bound' : ∫⁻ w in Ω, ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-ψt w)) ≤
      ENNReal.ofReal (A₀ / m) := hv_bound.trans hg_int
  have hv_psi_bound : ∫⁻ w in Ω, ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-2 * ψ w)) ≤
      ENNReal.ofReal (A₀ / m) := by
    refine (setLIntegral_mono' isOpen_compl_singleton.measurableSet fun w hw ↦ ?_).trans hv_bound'
    refine ENNReal.ofReal_le_ofReal ?_
    have hwnon := BOC.wFun_nonpos ha hab (sub_ne_zero.mpr hw)
    have hexp : Real.exp (-2 * ψ w) ≤ Real.exp (-ψt w) := by
      simp only [ψt]; exact Real.exp_le_exp.mpr (by linarith)
    gcongr
  let Ω₀ : Set ℂ := ball z (1 / 2) \ {z}
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.sdiff isClosed_singleton
  have hΩ₀_sub : Ω₀ ⊆ Ω := fun w hw ↦ hw.2
  obtain ⟨V, hV_diff, hV_ae⟩ := BOC.IsWeakDbarSol.exists_holomorphic hΩ₀_open
    ((hv_sol.mono hΩ₀_sub).congr hΩ₀_open fun w hw ↦ by simp [hg_zero_ball w hw.1])
  have hV_L2 : ∫⁻ w in ball z (1 / 2), ENNReal.ofReal (‖V w‖ ^ 2 / ‖w - z‖ ^ 2) < ∞ := by
    obtain ⟨B_ψ, hB_ψ⟩ := (isCompact_closedBall z (1 / 2)).exists_bound_of_continuousOn
      hψ_cd.continuous.continuousOn
    have hB_ψ' : ∀ w ∈ Ω₀, ψ w ≤ B_ψ := fun w hw ↦
      (le_abs_self _).trans (hB_ψ w (ball_subset_closedBall hw.1))
    have hset_ae : (ball z (1 / 2) : Set ℂ) =ᵐ[volume] Ω₀ := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun w hw ↦ by_contra fun hne ↦ hw.2 ⟨hw.1, hne⟩)
        (measure_singleton z), by rw [sdiff_eq_empty.mpr sdiff_subset, measure_empty]⟩
    rw [setLIntegral_congr hset_ae]
    have hpt_V : ∀ w ∈ Ω₀, ENNReal.ofReal (‖V w‖ ^ 2 / ‖w - z‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp (2 * B_ψ + C_s)) *
          ENNReal.ofReal (‖V w‖ ^ 2 * Real.exp (-ψt w)) := fun w hw ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw_norm : ‖w - z‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hw.1
      have hw_sq : ‖w - z‖ ^ 2 ≤ 1 / 4 := calc
        ‖w - z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm.le 2
        _ = 1 / 4 := by norm_num
      have hcs_le := (abs_le.mp (hC_s _ ⟨sq_nonneg _, hw_sq⟩)).2
      have hne : w - z ≠ 0 := sub_ne_zero.mpr hw.2
      have hexp : (‖w - z‖ ^ 2)⁻¹ ≤ Real.exp (2 * B_ψ + C_s) * Real.exp (-ψt w) := calc
        (‖w - z‖ ^ 2)⁻¹ = Real.exp (-Real.log (‖w - z‖ ^ 2)) := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ ≤ Real.exp (2 * B_ψ + C_s - ψt w) := by
              refine Real.exp_le_exp.mpr ?_
              have hbw' := hB_ψ' w hw
              simp only [ψt, show BOC.wFun a b (w - z) =
                Real.log (‖w - z‖ ^ 2) + BOC.sFun a b (‖w - z‖ ^ 2) from rfl]; linarith
          _ = Real.exp (2 * B_ψ + C_s) * Real.exp (-ψt w) := by
              rw [sub_eq_add_neg, Real.exp_add]
      calc ‖V w‖ ^ 2 / ‖w - z‖ ^ 2 = ‖V w‖ ^ 2 * (‖w - z‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ ‖V w‖ ^ 2 * (Real.exp (2 * B_ψ + C_s) * Real.exp (-ψt w)) := by gcongr
        _ = Real.exp (2 * B_ψ + C_s) * (‖V w‖ ^ 2 * Real.exp (-ψt w)) := by ring
    have hV_congr : ∫⁻ w in Ω₀, ENNReal.ofReal (‖V w‖ ^ 2 * Real.exp (-ψt w)) =
        ∫⁻ w in Ω₀, ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-ψt w)) := by
      refine lintegral_congr_ae ?_; filter_upwards [hV_ae] with w hw; rw [hw]
    calc ∫⁻ w in Ω₀, ENNReal.ofReal (‖V w‖ ^ 2 / ‖w - z‖ ^ 2)
        ≤ ∫⁻ w in Ω₀, ENNReal.ofReal (Real.exp (2 * B_ψ + C_s)) *
            ENNReal.ofReal (‖V w‖ ^ 2 * Real.exp (-ψt w)) :=
          setLIntegral_mono' hΩ₀_open.measurableSet hpt_V
      _ = ENNReal.ofReal (Real.exp (2 * B_ψ + C_s)) *
            ∫⁻ w in Ω₀, ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-ψt w)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hV_congr]
      _ ≤ ENNReal.ofReal (Real.exp (2 * B_ψ + C_s)) * ENNReal.ofReal (A₀ / m) := by
          gcongr; exact (lintegral_mono_set hΩ₀_sub).trans hv_bound'
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  obtain ⟨V_ext, hV_ext_diff, hV_ext_z, hV_ext_eq⟩ :=
    BOC.removable_of_lintegral_div_normSq (by norm_num : (0 : ℝ) < 1 / 2) hV_diff hV_L2
  have hf₀_sol : BOC.IsWeakDbarSol Ω f₀ g :=
    (BOC.isWeakDbarSol_of_contDiffOn isOpen_univ
      (hf₀_cd.of_le (by norm_num)).contDiffOn).mono (subset_univ Ω)
  have hfv_sol : BOC.IsWeakDbarSol Ω (f₀ - v) 0 := by
    simpa only [sub_self] using BOC.IsWeakDbarSol.sub hf₀_sol hv_sol
  obtain ⟨F₀, hF₀_diff, hF₀_ae⟩ :=
    BOC.IsWeakDbarSol.exists_holomorphic isOpen_compl_singleton hfv_sol
  have hF₀_near : ∀ w ∈ Ω₀, F₀ w = f₀ w - V_ext w := by
    have hF₀_ae0 : F₀ =ᵐ[volume.restrict Ω₀] fun w ↦ f₀ w - V_ext w := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ₀_sub hF₀_ae, hV_ae,
        ae_restrict_mem hΩ₀_open.measurableSet] with w hw1 hw2 hw0
      rw [← hw1, Pi.sub_apply, hw2, hV_ext_eq w hw0]
    exact Measure.eqOn_open_of_ae_eq hF₀_ae0 hΩ₀_open (hF₀_diff.continuousOn.mono hΩ₀_sub)
      ((hf₀_cd.continuous.continuousOn).sub (hV_ext_diff.continuousOn.mono sdiff_subset))
  let F : ℂ → ℂ := Function.update F₀ z (Real.exp (ψ z) : ℂ)
  have hF_diff : Differentiable ℂ F := fun w ↦ by
    by_cases hwz : w = z
    · subst hwz
      have hev : F =ᶠ[𝓝 w] fun u ↦ f₀ u - V_ext u := by
        filter_upwards [ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
        by_cases huz : u = w
        · subst huz
          have hf₀_z : f₀ u = (Real.exp (ψ u) : ℂ) := by
            simp [f₀, hχc_one u (mem_closedBall_self (by norm_num)), hh_z, Complex.ofReal_exp]
          simp [F, hf₀_z, hV_ext_z]
        · simp [F, Function.update_of_ne huz, hF₀_near u ⟨hu, huz⟩]
      have hf₀_hol : DifferentiableAt ℂ f₀ w := by
        have hev_f₀ : f₀ =ᶠ[𝓝 w] fun u ↦ Complex.exp ((ψ w : ℂ) + h u) := by
          filter_upwards [ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
          simp [f₀, hχc_one u (ball_subset_closedBall hu)]
        exact (((hh_diff.differentiableAt (isOpen_ball.mem_nhds
          (mem_ball_self (by norm_num)))).const_add _).cexp).congr_of_eventuallyEq hev_f₀
      exact (hf₀_hol.sub
        (hV_ext_diff.differentiableAt (ball_mem_nhds w (by norm_num)))).congr_of_eventuallyEq hev
    · have hwΩ : w ∈ Ω := hwz
      have hev : F =ᶠ[𝓝 w] F₀ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hwΩ] with u hu
        exact Function.update_of_ne hu _ _
      exact (hF₀_diff.differentiableAt
        (isOpen_compl_singleton.mem_nhds hwΩ)).congr_of_eventuallyEq hev
  have hF_z : F z = (Real.exp (ψ z) : ℂ) := Function.update_self _ _ _
  have hF_ae_Ω : (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) =ᵐ[volume.restrict Ω]
      fun w ↦ (f₀ w - v w) * (Real.exp (-ψ w) : ℂ) := by
    filter_upwards [hF₀_ae, ae_restrict_mem isOpen_compl_singleton.measurableSet] with w hw hwΩ
    dsimp only [F]; rw [Function.update_of_ne hwΩ, ← hw]; rfl
  have hvol_Ω : volume.restrict Ω = volume := by
    have hset : (Ω : Set ℂ) =ᵐ[volume] univ := by
      rw [ae_eq_set]
      refine ⟨by rw [sdiff_eq_empty.mpr (subset_univ _), measure_empty],
        measure_mono_null (fun w hw ↦ by_contra fun hne ↦ hw.2 hne) (measure_singleton z)⟩
    rw [Measure.restrict_congr_set hset, Measure.restrict_univ]
  have hf₀_norm : eLpNorm (fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (Real.pi * Real.exp (192 * M))) := by
    refine eLpNorm_two_le_sqrt_of_lintegral hψ_cd.continuous hf₀_cd.continuous.aestronglyMeasurable
      (by positivity) ?_
    have hsupp' : Function.support
        (fun w ↦ ENNReal.ofReal (‖f₀ w‖ ^ 2 * Real.exp (-2 * ψ w))) ⊆ ball z 1 := fun w hw ↦ by
      by_contra hnw; simp [f₀, hχc_zero w hnw] at hw
    rw [← setLIntegral_eq_of_support_subset hsupp']
    calc ∫⁻ w in ball z 1, ENNReal.ofReal (‖f₀ w‖ ^ 2 * Real.exp (-2 * ψ w))
        ≤ ∫⁻ _ in ball z 1, ENNReal.ofReal (Real.exp (192 * M)) := by
          refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
          have hval := (abs_le.mp (hh_val w (ball_subset_ball (by norm_num) hw))).1
          have hχ1 : ‖χc w‖ ≤ 1 := by
            simp only [χc, Complex.norm_real, Real.norm_of_nonneg χ₀.nonneg]; exact χ₀.le_one
          have hfn : ‖f₀ w‖ ^ 2 ≤ Real.exp (2 * ψ z + 2 * (h w).re) := by
            rw [show f₀ w = χc w * Complex.exp ((ψ z : ℂ) + h w) from rfl,
              norm_mul, Complex.norm_exp, add_re, ofReal_re, mul_pow,
              show Real.exp (ψ z + (h w).re) ^ 2 = Real.exp (2 * ψ z + 2 * (h w).re) by
                rw [sq, ← Real.exp_add]; congr 1; ring]
            have hχ2 : ‖χc w‖ ^ 2 ≤ 1 := by nlinarith [hχ1, norm_nonneg (χc w)]
            simpa using mul_le_mul_of_nonneg_right hχ2 (Real.exp_pos _).le
          calc ‖f₀ w‖ ^ 2 * Real.exp (-2 * ψ w)
              ≤ Real.exp (2 * ψ z + 2 * (h w).re) * Real.exp (-2 * ψ w) := by gcongr
            _ ≤ Real.exp (192 * M) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      _ = ENNReal.ofReal (Real.pi * Real.exp (192 * M)) := by
          rw [setLIntegral_const, BOC.volume_ball_complex z zero_le_one, one_pow, mul_one,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]; ring_nf
  have hv_norm : eLpNorm (fun w ↦ v w * (Real.exp (-ψ w) : ℂ)) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt (A₀ / m)) := by
    have hv_meas_Ω : AEStronglyMeasurable (fun w ↦ v w * (Real.exp (-ψ w) : ℂ))
        (volume.restrict Ω) :=
      hv_sol.1.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp hψ_cd.continuous.neg.rexp).aestronglyMeasurable
    refine l2_norm_le_sqrt_of_sq_le hv_meas_Ω (by positivity) ?_
    have hcongr : ∫⁻ w in Ω, ‖v w * (Real.exp (-ψ w) : ℂ)‖ₑ ^ (2 : ℝ) =
        ∫⁻ w in Ω, ENNReal.ofReal (‖v w‖ ^ 2 * Real.exp (-2 * ψ w)) :=
      setLIntegral_congr_fun isOpen_compl_singleton.measurableSet fun w _ ↦ eNorm_mul_exp_sq w
    rw [hcongr]; exact hv_psi_bound
  have hF_norm : fockNorm ψ 2 F ≤
      ENNReal.ofReal (Real.sqrt (Real.pi * Real.exp (192 * M)) + Real.sqrt (A₀ / m)) := by
    simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
    rw [← hvol_Ω, eLpNorm_congr_ae hF_ae_Ω,
      show (fun w ↦ (f₀ w - v w) * (Real.exp (-ψ w) : ℂ)) =
        (fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) - (fun w ↦ v w * (Real.exp (-ψ w) : ℂ)) by
          ext w; simp [sub_mul]]
    calc eLpNorm ((fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) -
            (fun w ↦ v w * (Real.exp (-ψ w) : ℂ))) 2 (volume.restrict Ω)
        ≤ eLpNorm (fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) 2 (volume.restrict Ω) +
            eLpNorm (fun w ↦ v w * (Real.exp (-ψ w) : ℂ)) 2 (volume.restrict Ω) :=
          eLpNorm_sub_le one_le_two
      _ ≤ eLpNorm (fun w ↦ f₀ w * (Real.exp (-ψ w) : ℂ)) 2 volume +
            eLpNorm (fun w ↦ v w * (Real.exp (-ψ w) : ℂ)) 2 (volume.restrict Ω) := by
          gcongr; exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi * Real.exp (192 * M))) +
            ENNReal.ofReal (Real.sqrt (A₀ / m)) := add_le_add hf₀_norm hv_norm
      _ = ENNReal.ofReal (Real.sqrt (Real.pi * Real.exp (192 * M)) + Real.sqrt (A₀ / m)) :=
          (ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).symm
  let f : ℂ → ℂ := fun w ↦ (Real.exp (φ z - ψ z) : ℂ) * F w
  have hf_diff : Differentiable ℂ f := hF_diff.const_mul _
  have hf_z : f z = (Real.exp (φ z) : ℂ) := by
    simp only [f, hF_z, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
  have hf_norm : fockNorm φ 2 f ≤ ENNReal.ofReal A := by
    have h1 := fockNorm_le_of_abs_sub_le hφ.subharmonic.continuous.measurable
      hψ_cd.continuous.measurable
      (fun w ↦ by rw [abs_sub_comm, abs_of_nonneg (hψ_sub' w).1]; exact (hψ_sub' w).2) 2 f
    have h2 : fockNorm ψ 2 f ≤ fockNorm ψ 2 F := by
      have hexp_le1 : ‖(Real.exp (φ z - ψ z) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        linarith [(hψ_sub' z).1]
      simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
      rw [show (fun w ↦ f w * (Real.exp (-ψ w) : ℂ)) =
          (Real.exp (φ z - ψ z) : ℂ) • (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) by
            ext w; simp [f, mul_assoc],
        eLpNorm_const_smul]
      calc ‖(Real.exp (φ z - ψ z) : ℂ)‖ₑ * eLpNorm (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) 2 volume
          ≤ 1 * eLpNorm (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) 2 volume := by
            gcongr; rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hexp_le1
        _ = eLpNorm (fun w ↦ F w * (Real.exp (-ψ w) : ℂ)) 2 volume := one_mul _
    calc fockNorm φ 2 f ≤ ENNReal.ofReal (Real.exp M) * fockNorm ψ 2 F :=
          h1.trans (mul_le_mul_of_nonneg_left h2 bot_le)
      _ ≤ ENNReal.ofReal (Real.exp M) *
            ENNReal.ofReal (Real.sqrt (Real.pi * Real.exp (192 * M)) + Real.sqrt (A₀ / m)) :=
          mul_le_mul_of_nonneg_left hF_norm bot_le
      _ = ENNReal.ofReal A := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hf_mem : MemFock φ 2 f := ⟨hf_diff, hf_norm.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨him, hcs⟩ := bergmanKernel_diag_cs_le hφ.subharmonic.continuous hK hf_mem z
  refine ⟨?_, him⟩
  have hfn_real : (fockNorm φ 2 f).toReal ≤ A := ENNReal.toReal_le_of_le_ofReal hA.le hf_norm
  have hnorm_fz : ‖f z‖ ^ 2 = Real.exp (2 * φ z) := by
    rw [hf_z, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1; ring
  have hK_nn : 0 ≤ (K z z).re := by
    by_contra hlt; rw [not_le] at hlt
    have hle0 : (K z z).re * (fockNorm φ 2 f).toReal ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlt.le (sq_nonneg _)
    linarith [Real.exp_pos (2 * φ z), hnorm_fz, hcs]
  have hle : Real.exp (2 * φ z) ≤ (K z z).re * A ^ 2 := calc
    Real.exp (2 * φ z) = ‖f z‖ ^ 2 := hnorm_fz.symm
    _ ≤ (K z z).re * (fockNorm φ 2 f).toReal ^ 2 := hcs
    _ ≤ (K z z).re * A ^ 2 := by gcongr
  rw [← div_le_iff₀ (sq_pos_of_pos hA), div_eq_mul_inv, mul_comm] at hle
  exact hle

/-- Auxiliary version of `BD.exists_uniform_peak`. -/
theorem exists_uniform_peak_aux {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ z : ℂ, ∃ f : ℂ → ℂ,
      MemFock φ p f ∧ f z = (Real.exp (φ z) : ℂ) ∧ fockNorm φ p f ≤ C := by
  obtain ⟨C_B, ε, hC_B, hε, hB⟩ := theoremB_aux m M hφ.hm hφ.hmM
  obtain ⟨K, hK, hK_bd⟩ := hB φ μ hφ
  obtain ⟨c, hc, hdiag⟩ := bergmanKernel_diag_lower_aux m M hφ.hm hφ.hmM
  set C_peak : ℝ := (C_B / c) * max 1 (2 * Real.pi / ε ^ 2)
  have hC_peak : 0 < C_peak := by positivity
  refine ⟨C_peak.toNNReal, Real.toNNReal_pos.mpr hC_peak, fun z ↦ ?_⟩
  obtain ⟨hdiag_re, hdiag_im⟩ := hdiag φ μ hφ K hK z
  have hKzz_pos : 0 < (K z z).re := lt_of_lt_of_le (by positivity) hdiag_re
  have hKzz_ne : K z z ≠ 0 := fun h0 ↦ by simp [h0] at hKzz_pos
  have hKzz_norm : c * Real.exp (2 * φ z) ≤ ‖K z z‖ := by
    have hre : ‖K z z‖ = (K z z).re := by
      rw [← Complex.re_add_im (K z z), hdiag_im, ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_of_nonneg hKzz_pos.le, Complex.ofReal_re]
    rwa [hre]
  let f : ℂ → ℂ := fun w ↦ (K w z / K z z) * (Real.exp (φ z) : ℂ)
  have hf_diff : Differentiable ℂ f := (((hK.1 z).1.div_const _).mul_const _)
  have hf_z : f z = (Real.exp (φ z) : ℂ) := by simp [f, div_self hKzz_ne]
  have hf_pt : ∀ w, ‖f w‖ * Real.exp (-φ w) ≤ (C_B / c) * Real.exp (-ε * dist w z) := fun w ↦ by
    simp only [f, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (φ w + φ z - ε * dist w z) * Real.exp (φ z) * Real.exp (-φ w) =
        Real.exp (2 * φ z) * Real.exp (-ε * dist w z) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2ne : Real.exp (2 * φ z) ≠ 0 := (Real.exp_pos _).ne'
    calc (‖K w z‖ / ‖K z z‖) * Real.exp (φ z) * Real.exp (-φ w)
        ≤ (C_B * Real.exp (φ w + φ z - ε * dist w z)) / (c * Real.exp (2 * φ z)) *
            Real.exp (φ z) * Real.exp (-φ w) := by gcongr; exact hK_bd w z
      _ = C_B * (Real.exp (φ w + φ z - ε * dist w z) * Real.exp (φ z) * Real.exp (-φ w)) /
            (c * Real.exp (2 * φ z)) := by ring
      _ = (C_B / c) * Real.exp (-ε * dist w z) := by rw [hexp]; field_simp [h2ne]
  have hf_norm : fockNorm φ p f ≤ (C_peak.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C_peak hC_peak.le]
    by_cases hp_inf : p = ∞
    · simp only [fockNorm, hp_inf, ↓reduceIte]
      refine iSup_le fun w ↦ ENNReal.ofReal_le_ofReal ?_
      have hexp1 : Real.exp (-ε * dist w z) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hε.le, (dist_nonneg : 0 ≤ dist w z)])
      calc ‖f w‖ * Real.exp (-φ w) ≤ (C_B / c) * Real.exp (-ε * dist w z) := hf_pt w
        _ ≤ (C_B / c) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ ≤ (C_B / c) * max 1 (2 * Real.pi / ε ^ 2) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      set q : ℝ := p.toReal
      have hq1 : 1 ≤ q := ENNReal.toReal_mono hp_inf hp
      have hq0 : 0 < q := by linarith
      have hm_f : AEStronglyMeasurable (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) volume :=
        (hf_diff.continuous.mul
          (Complex.continuous_ofReal.comp hφ.subharmonic.continuous.neg.rexp)).aestronglyMeasurable
      have hpow : eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume ^ q ≤
          ENNReal.ofReal ((C_B / c) ^ q * (2 * Real.pi / ε ^ 2)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hm_f, one_div,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
        calc ∫⁻ w, ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ ^ q
            ≤ ∫⁻ w, ENNReal.ofReal ((C_B / c) ^ q) *
                ENNReal.ofReal (Real.exp (-(q * ε) * dist w z)) := by
              refine lintegral_mono fun w ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
                ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
              calc (‖f w‖ * Real.exp (-φ w)) ^ q
                  ≤ ((C_B / c) * Real.exp (-ε * dist w z)) ^ q :=
                    Real.rpow_le_rpow (by positivity) (hf_pt w) hq0.le
                _ = (C_B / c) ^ q * Real.exp (-(q * ε) * dist w z) := by
                    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
                    congr 2; ring
          _ = ENNReal.ofReal ((C_B / c) ^ q) * ENNReal.ofReal (2 * Real.pi / (q * ε) ^ 2) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_exp_neg_mul_dist z (by positivity)]
          _ ≤ ENNReal.ofReal ((C_B / c) ^ q * (2 * Real.pi / ε ^ 2)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hq_sq : ε ^ 2 ≤ (q * ε) ^ 2 :=
                pow_le_pow_left₀ hε.le (le_mul_of_one_le_left hε.le hq1) 2
              have hdiv : 2 * Real.pi / (q * ε) ^ 2 ≤ 2 * Real.pi / ε ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hq_sq
              gcongr
      have hnorm_le := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hq0.le)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq0.le),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at hnorm_le
      simp only [fockNorm, hp_inf, ↓reduceIte]
      refine hnorm_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmax_rpow : (2 * Real.pi / ε ^ 2) ^ (1 / q) ≤ max 1 (2 * Real.pi / ε ^ 2) := by
        rcases le_or_gt (2 * Real.pi / ε ^ 2) 1 with h1 | h1
        · exact (Real.rpow_le_one (by positivity) h1 (by positivity)).trans (le_max_left _ _)
        · have hq_inv : 1 / q ≤ 1 := div_le_one_of_le₀ hq1 hq0.le
          exact ((Real.rpow_le_rpow_of_exponent_le h1.le hq_inv).trans_eq
            (Real.rpow_one _)).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left hmax_rpow (by positivity)
  exact ⟨f, ⟨hf_diff, hf_norm.trans_lt ENNReal.coe_lt_top⟩, hf_z, hf_norm⟩

end BD
