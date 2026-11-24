import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations

/-!
# M06 — Beurling compactwise limits, Lemma 3, and Theorem 3

Properties of Fréchet distance and Beurling compactwise convergence `Q_j ⇀ Q`, sequential
compactness of closed subsets of `ℂ` and of the hull `W(Γ, φ)`, **Lemma 3** (stability of sampling
under compactwise limits for all `1 ≤ p ≤ ∞`, pp. 255–256), and **Theorem 3** (Beurling's
uniqueness characterization of `𝓕^∞_φ`-sampling sequences, p. 256).

See `blueprint/M06_CompactwiseLimits.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Auxiliary lemmas for Fréchet distance and compactwise convergence -/

lemma infEDist_lt_ofReal_iff {z : ℂ} {S : Set ℂ} {r : ℝ} (hr : 0 < r) :
    infEDist z S < ENNReal.ofReal r ↔ ∃ w ∈ S, dist z w < r := by
  constructor
  · intro h
    rw [Metric.infEDist_lt_iff] at h
    obtain ⟨w, hwS, hw⟩ := h
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hw
    exact ⟨w, hwS, hw⟩
  · rintro ⟨w, hwS, hw⟩
    refine lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hwS) ?_
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]

lemma frechetDist_symm (Q R : Set ℂ) : frechetDist Q R = frechetDist R Q := by
  simp only [frechetDist, max_comm]

lemma iSup_infEDist_le_frechetDist (Q R : Set ℂ) :
    (⨆ z ∈ Q, infEDist z R) ≤ frechetDist Q R :=
  le_max_left _ _

lemma infEDist_le_frechetDist_of_mem {Q R : Set ℂ} {z : ℂ} (hz : z ∈ Q) :
    infEDist z R ≤ frechetDist Q R :=
  (le_iSup₂ (f := fun z _ ↦ infEDist z R) z hz).trans (iSup_infEDist_le_frechetDist Q R)

lemma frechetDist_triangle (A B C : Set ℂ) :
    frechetDist A C ≤ frechetDist A B + frechetDist B C := by
  have half : ∀ X Y Z : Set ℂ,
      (⨆ x ∈ X, infEDist x Z) ≤ frechetDist X Y + frechetDist Y Z := by
    intro X Y Z
    refine iSup₂_le fun x hx ↦ ?_
    have hxy : infEDist x Z ≤ infEDist x Y + frechetDist Y Z := by
      rcases eq_or_ne (frechetDist Y Z) ⊤ with htop | _hne
      · simp [htop]
      · refine tsub_le_iff_right.mp ?_
        refine Metric.le_infEDist.mpr fun y hy ↦ tsub_le_iff_right.mpr ?_
        calc infEDist x Z ≤ edist x y + infEDist y Z := Metric.infEDist_le_edist_add_infEDist
          _ ≤ edist x y + frechetDist Y Z := by gcongr; exact infEDist_le_frechetDist_of_mem hy
    calc infEDist x Z ≤ infEDist x Y + frechetDist Y Z := hxy
      _ ≤ frechetDist X Y + frechetDist Y Z := by
          gcongr; exact infEDist_le_frechetDist_of_mem hx
  refine max_le (half A B C) ?_
  simpa only [add_comm (frechetDist A B), frechetDist_symm] using half C B A

lemma notMem_frontier_closedBall_of_dist_lt {z w : ℂ} {r : ℝ} (h : dist z w < r) :
    w ∉ frontier (closedBall z r) := by
  rw [frontier_closedBall' z r, mem_sphere_iff_norm, dist_comm] at *
  intro heq
  rw [dist_eq_norm] at h
  linarith

lemma tendstoCompactwise_comp {Qs : ℕ → Set ℂ} {Q : Set ℂ}
    (hconv : TendstoCompactwise Qs Q) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoCompactwise (fun j ↦ Qs (σ j)) Q :=
  fun D hD ↦ (hconv D hD).comp hσ.tendsto_atTop


/-! ### Lemma 3 — Stability of sampling under compactwise limits -/

private lemma cutProfile_shift_scale (a b t : ℝ) :
    BOC.cutProfile a b t = BOC.cutProfile 0 1 ((t - a) / (b - a)) := by
  simp [BOC.cutProfile]

private lemma cutProfile_deriv_shift_scale (a b t : ℝ) :
    deriv (BOC.cutProfile a b) t =
      deriv (BOC.cutProfile 0 1) ((t - a) / (b - a)) / (b - a) := by
  have hfn' : BOC.cutProfile a b =
      (BOC.cutProfile 0 1 ∘ fun s ↦ (s - a) / (b - a)) :=
    funext (cutProfile_shift_scale a b)
  have hd_aff : HasDerivAt (fun s ↦ (s - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have hβ_diff : Differentiable ℝ (BOC.cutProfile 0 1) :=
    (BOC.contDiff_cutProfile 0 1).differentiable (by simp)
  have hcomp : HasDerivAt (BOC.cutProfile 0 1 ∘ fun s ↦ (s - a) / (b - a))
      (deriv (BOC.cutProfile 0 1) ((t - a) / (b - a)) * (1 / (b - a))) t :=
    (hβ_diff ((t - a) / (b - a))).hasDerivAt.comp t hd_aff
  rw [hfn', hcomp.deriv, mul_one_div]

private lemma radialCutoff_props {R B₀ : ℝ} (hR : 2 < R) (hB₀ : 0 ≤ B₀)
    (hderiv : ∀ s : ℝ, |deriv (BOC.cutProfile 0 1) s| ≤ B₀) :
    let χ : ℂ → ℝ := fun z ↦ BOC.cutProfile ((R - 1) ^ 2) (R ^ 2) (‖z‖ ^ 2)
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ z, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ z, ‖z‖ ≤ R - 1 → χ z = 1) ∧ (∀ z, R ≤ ‖z‖ → χ z = 0) ∧
    (∀ z, ‖z‖ < R - 1 → dbar (BOC.cplx χ) z = 0) ∧
    (∀ z, R < ‖z‖ → dbar (BOC.cplx χ) z = 0) ∧
    (∀ z, ‖dbar (BOC.cplx χ) z‖ ≤ B₀) := by
  intro χ
  have hlt : (R - 1) ^ 2 < R ^ 2 := by nlinarith
  have hcd : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (BOC.contDiff_cutProfile _ _).comp (contDiff_norm_sq ℝ)
  have hmem : ∀ z, χ z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ BOC.cutProfile_mem_Icc _ _ _
  have h1 : ∀ z, ‖z‖ ≤ R - 1 → χ z = 1 := fun z hz ↦
    BOC.cutProfile_of_le hlt (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have h0 : ∀ z, R ≤ ‖z‖ → χ z = 0 := fun z hz ↦
    BOC.cutProfile_of_ge hlt (pow_le_pow_left₀ (by linarith) hz 2)
  have hd_in : ∀ z, ‖z‖ < R - 1 → dbar (BOC.cplx χ) z = 0 := fun z hz ↦ by
    have hev : BOC.cplx χ =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [(isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))] with w hw
      simp [BOC.cplx, h1 w (mem_ball_zero_iff.mp hw).le]
    rw [dbar_eq_boc_dbar, BOC.dbar_congr hev]
    simp [BOC.dbar]
  have hd_out : ∀ z, R < ‖z‖ → dbar (BOC.cplx χ) z = 0 := fun z hz ↦ by
    have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hev : BOC.cplx χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      simp [BOC.cplx, h0 w (le_of_lt hw)]
    rw [dbar_eq_boc_dbar, BOC.dbar_congr hev]
    simp [BOC.dbar]
  have hd_bd : ∀ z, ‖dbar (BOC.cplx χ) z‖ ≤ B₀ := fun z ↦ by
    by_cases hz : R < ‖z‖
    · rw [hd_out z hz, norm_zero]; exact hB₀
    · push Not at hz
      have hG : DifferentiableAt ℝ (BOC.cutProfile ((R - 1) ^ 2) (R ^ 2)) (‖z‖ ^ 2) :=
        (BOC.contDiff_cutProfile _ _).differentiable (by simp) _
      rw [dbar_eq_boc_dbar, BOC.dbar_cplx_comp_normSq hG, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hderiv_eq : deriv (BOC.cutProfile ((R - 1) ^ 2) (R ^ 2)) (‖z‖ ^ 2) =
          deriv (BOC.cutProfile 0 1) ((‖z‖ ^ 2 - (R - 1) ^ 2) / (R ^ 2 - (R - 1) ^ 2)) /
            (R ^ 2 - (R - 1) ^ 2) :=
        cutProfile_deriv_shift_scale _ _ _
      have hdiff : R ^ 2 - (R - 1) ^ 2 = 2 * R - 1 := by ring
      rw [hderiv_eq, hdiff, abs_div, abs_of_pos (by linarith : 0 < 2 * R - 1)]
      have hRratio : ‖z‖ / (2 * R - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc |deriv (BOC.cutProfile 0 1) _| / (2 * R - 1) * ‖z‖
          = |deriv (BOC.cutProfile 0 1) _| * (‖z‖ / (2 * R - 1)) := by ring
        _ ≤ B₀ * 1 := mul_le_mul (hderiv _) hRratio (div_nonneg (norm_nonneg z) (by linarith)) hB₀
        _ = B₀ := mul_one _
  exact ⟨hcd, hmem, h1, h0, hd_in, hd_out, hd_bd⟩

private lemma rpow_sub_one_le_one_sub_rpow {ε q : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : 1 ≤ q) :
    1 - ε ≤ (1 - ε ^ q) ^ (1 / q) := by
  have h1 : (1 - ε) ^ q ≤ 1 - ε := Real.rpow_le_self_of_le_one (by linarith) (by linarith) hq
  have h2 : ε ^ q ≤ ε := Real.rpow_le_self_of_le_one hε0 hε1 hq
  have hpow : (1 - ε) ^ q ≤ 1 - ε ^ q := by linarith
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel (by linarith), Real.rpow_one] at hroot

private lemma seqNorm_union_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (A B : Set ℂ) (g : ℂ → ℂ) :
    seqNorm φ p (A ∪ B) g ≤ seqNorm φ p A g + seqNorm φ p B g := by
  classical
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := by linarith
  simp only [seqNorm, hp', ↓reduceIte]
  let F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ^ q
  have hsum : (∑' γ : ↥(A ∪ B), F γ) ≤ (∑' γ : A, F γ) + ∑' γ : B, F γ := by
    simp_rw [tsum_subtype]
    rw [← tsum_add]
    refine tsum_le_tsum fun z ↦ ?_
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> simp [hzA, hzB]
  calc (∑' γ : ↥(A ∪ B), F γ) ^ (1 / q)
      ≤ ((∑' γ : A, F γ) + ∑' γ : B, F γ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ ≤ (∑' γ : A, F γ) ^ (1 / q) + (∑' γ : B, F γ) ^ (1 / q) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (div_le_one_of_le₀ hq hq0.le)

private lemma seqNorm_sub_le_finset {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {A : Set ℂ} (hA : A.Finite) (f₁ f₂ : ℂ → ℂ) :
    seqNorm φ p A (fun z ↦ f₁ z - f₂ z) ≤ seqNorm φ p A f₁ + seqNorm φ p A f₂ := by
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  simp only [seqNorm, hp', ↓reduceIte]
  have hfin : ∀ h : ℂ → ℂ, (∑' γ : A, ENNReal.ofReal (‖h γ‖ * Real.exp (-φ γ)) ^ q) =
      ∑ γ ∈ hA.toFinset, ENNReal.ofReal (‖h γ‖ * Real.exp (-φ γ)) ^ q := fun h ↦ by
    rw [tsum_subtype A (fun γ ↦ ENNReal.ofReal (‖h γ‖ * Real.exp (-φ γ)) ^ q),
      tsum_eq_sum (s := hA.toFinset) fun x hx ↦ by simp [hA.mem_toFinset.not.mp hx]]
    exact Finset.sum_congr rfl fun b hb ↦ indicator_of_mem (hA.mem_toFinset.mp hb) _
  rw [hfin (fun z ↦ f₁ z - f₂ z), hfin f₁, hfin f₂]
  calc (∑ γ ∈ hA.toFinset, ENNReal.ofReal (‖f₁ γ - f₂ γ‖ * Real.exp (-φ γ)) ^ q) ^ (1 / q)
      ≤ (∑ γ ∈ hA.toFinset, (ENNReal.ofReal (‖f₁ γ‖ * Real.exp (-φ γ)) +
          ENNReal.ofReal (‖f₂ γ‖ * Real.exp (-φ γ))) ^ q) ^ (1 / q) := by
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun γ _ ↦
          ENNReal.rpow_le_rpow ?_ (by positivity)) (by positivity)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
          (Real.exp_pos _).le)
    _ ≤ (∑ γ ∈ hA.toFinset, ENNReal.ofReal (‖f₁ γ‖ * Real.exp (-φ γ)) ^ q) ^ (1 / q) +
        (∑ γ ∈ hA.toFinset, ENNReal.ofReal (‖f₂ γ‖ * Real.exp (-φ γ)) ^ q) ^ (1 / q) :=
        ENNReal.Lp_add_le _ _ _ hq

private lemma pointwise_le_of_eLpNorm_infty_le {G : ℂ → ℂ} (hG : Continuous G)
    {B : ℝ} (hB : 0 ≤ B) (hnorm : eLpNorm G ∞ volume ≤ ENNReal.ofReal B) (z : ℂ) :
    ‖G z‖ ≤ B := by
  by_contra hgt
  push Not at hgt
  have hopen : IsOpen {w : ℂ | B < ‖G w‖} := isOpen_lt continuous_const hG.norm
  have hpos : 0 < volume {w : ℂ | B < ‖G w‖} := hopen.measure_pos volume ⟨z, hgt⟩
  have hae : ∀ᵐ w ∂volume, ‖G w‖ₑ ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hG.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm] at hnorm
    exact (ENNReal.ae_le_essSup _).mono fun w hw ↦ hw.trans hnorm
  have hzero : volume {w : ℂ | B < ‖G w‖} = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) hae
    change ¬ (‖G w‖ₑ ≤ ENNReal.ofReal B)
    have hw' : B < ‖G w‖ := hw
    rw [not_le, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hB.trans_lt hw')).mpr hw'
  exact hpos.ne' hzero

private lemma lemma3_finite_unit_beta1 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {a : ℕ → ℂ}
    {Γ : Set ℂ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {Λ : Set ℂ} {ψ : ℂ → ℝ} {R : ℝ} {C_loc₀ : ℝ≥0}
    (hloc : ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ Γ : Set ℂ, (∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ₀ ≤ dist a b) →
        ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (⋃ γ ∈ Γ, ball γ 1) →
          seqNorm φ p Γ f ≤ C_loc₀ *
            eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p (volume.restrict (⋃ γ ∈ Γ, ball γ 1)))
    {C_A' C_loc C_χ ε : ℝ} (hCA_pos : 0 < C_A') (hCloc_pos : 0 < C_loc) (hCχ_pos : 0 < C_χ)
    (hCloc_le : (C_loc₀ : ℝ) ≤ C_loc) (hε : 0 < ε)
    {f g u_tilde : ℂ → ℂ} (hf : MemFock ψ p f) (hg_diff : Differentiable ℂ g)
    (hlt : seqNorm ψ p Λ f < ENNReal.ofReal ε)
    {j : ℕ} {η : ℝ} (hexp_η : Real.exp η = 8 / 7)
    (hj_phi : ∀ z ∈ closedBall (0 : ℂ) (R + 3), |phiTrans μ (a j) z - ψ z| ≤ η)
    {ρ₀ ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ ρ₀) (hρ_le2 : ρ ≤ δ₀ / 3) (hρ_le3 : ρ ≤ 1 / 2)
    (hj_frechet : frechetDist
        (((· - a j) '' Γ ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1)))
        ((Λ ∩ closedBall 0 (R - 1)) ∪ frontier (closedBall 0 (R - 1))) < ENNReal.ofReal ρ)
    (huc : ∀ x ∈ closedBall (0 : ℂ) (R - 1), ∀ y ∈ closedBall (0 : ℂ) (R - 1),
      dist x y < ρ₀ → dist (‖f x‖ * Real.exp (-ψ x)) (‖f y‖ * Real.exp (-ψ y)) <
        ε / (⌊(2 * (R - 1) / δ₀ + 1) ^ 2⌋₊ + 1 : ℝ))
    (hΓj_sep : ∀ u ∈ (· - a j) '' Γ, ∀ v ∈ (· - a j) '' Γ, u ≠ v → δ₀ ≤ dist u v)
    (hu_tilde_eq : ∀ z, ‖z‖ ≤ R - 1 → u_tilde z = f z - g z)
    (hu_tilde_norm : eLpNorm (fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
      volume ≤ ENNReal.ofReal (2 * C_A' * C_χ * ε)) :
    seqNorm (phiTrans μ (a j)) p {γ ∈ (· - a j) '' Γ | ‖γ‖ ≤ R - 2} g ≤
      ENNReal.ofReal ((4 + 2 * C_loc * C_A' * C_χ) * ε) := by
  classical
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := by linarith
  set Γj : Set ℂ := (· - a j) '' Γ
  set β₁ : Set ℂ := {γ ∈ Γj | ‖γ‖ ≤ R - 2}
  set D' : Set ℂ := closedBall (0 : ℂ) (R - 1)
  set N_R : ℕ := ⌊(2 * (R - 1) / δ₀ + 1) ^ 2⌋₊
  have hβ₁_sub : β₁ ⊆ Γj ∩ ball (0 : ℂ) (R - 1) := fun γ hγ ↦
    ⟨hγ.1, mem_ball_zero_iff.mpr (by linarith [hγ.2])⟩
  have hβ₁_fin : β₁.Finite :=
    (BOC.finite_inter_ball_of_sep hδ₀ hΓj_sep 0 (R - 1)).subset hβ₁_sub
  have hU₁ : (⋃ γ ∈ β₁, ball γ 1) ⊆ ball (0 : ℂ) (R - 1) := by
    refine iUnion₂_subset fun γ hγ z hz ↦ ?_
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖γ‖ + ‖z - γ‖ := norm_le_norm_add_norm_sub' _ _
    linarith [hγ.2]
  have hu_diff₁ : DifferentiableOn ℂ u_tilde (⋃ γ ∈ β₁, ball γ 1) := by
    refine (hf.1.sub hg_diff).differentiableOn.congr fun z hz ↦ ?_
    have hzR1 : ‖z‖ ≤ R - 1 := (mem_ball_zero_iff.mp (hU₁ hz)).le
    dsimp only [Pi.sub_apply]
    exact hu_tilde_eq z hzR1
  have hβ₁_u : seqNorm (phiTrans μ (a j)) p β₁ u_tilde ≤
      ENNReal.ofReal (2 * C_loc * C_A' * C_χ * ε) := by
    have hpp := hloc (phiTrans μ (a j)) (translateMeasure μ (a j)) m
      (phiTrans_isBoundedLapWeight hφ (a j)) β₁ (fun u hu v hv ↦ hΓj_sep u hu.1 v hv.1)
      u_tilde hu_diff₁
    calc seqNorm (phiTrans μ (a j)) p β₁ u_tilde
        ≤ C_loc₀ * eLpNorm (fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
            (volume.restrict (⋃ γ ∈ β₁, ball γ 1)) := hpp
      _ ≤ ENNReal.ofReal C_loc *
            eLpNorm (fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume := by
          gcongr
          · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hCloc_le
          · exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal C_loc * ENNReal.ofReal (2 * C_A' * C_χ * ε) := by gcongr
      _ = ENNReal.ofReal (2 * C_loc * C_A' * C_χ * ε) := by
          rw [← ENNReal.ofReal_mul hCloc_pos.le]; congr 1; ring
  have hlam_ex : ∀ γ : β₁, ∃ w ∈ Λ ∩ D', dist (γ : ℂ) w < ρ := fun ⟨γ, hγ⟩ ↦ by
    have hγD' : γ ∈ D' := mem_closedBall_zero_iff.mpr (by linarith [hγ.2])
    have hinf : infEDist γ ((Λ ∩ D') ∪ frontier D') < ENNReal.ofReal ρ :=
      (infEDist_le_frechetDist_of_mem (Or.inl ⟨hγ.1, hγD'⟩)).trans_lt hj_frechet
    obtain ⟨w, hw, hdw⟩ := (infEDist_lt_ofReal_iff hρ_pos).mp hinf
    rcases hw with hwΛ | hwf
    · exact ⟨w, hwΛ, hdw⟩
    · exfalso
      rw [frontier_closedBall' 0 (R - 1), mem_sphere_iff_norm, sub_zero] at hwf
      have htri : R - 1 ≤ ‖γ‖ + dist γ w := by
        rw [← hwf]; simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' w γ
      linarith [hγ.2]
  choose lam_map hlam_mem hlam_dist using hlam_ex
  have hlam_inj : Function.Injective lam_map := by
    intro γ₁ γ₂ heq
    by_contra hne
    have hne' : (γ₁ : ℂ) ≠ (γ₂ : ℂ) := fun he ↦ hne (Subtype.ext he)
    have hsep12 := hΓj_sep γ₁.1 γ₁.2.1 γ₂.1 γ₂.2.1 hne'
    have htri : dist (γ₁ : ℂ) (γ₂ : ℂ) ≤
        dist (γ₁ : ℂ) (lam_map γ₁) + dist (γ₂ : ℂ) (lam_map γ₂) := by
      have h2 : dist (lam_map γ₁) (γ₂ : ℂ) = dist (γ₂ : ℂ) (lam_map γ₂) := by
        rw [heq, dist_comm]
      calc dist (γ₁ : ℂ) (γ₂ : ℂ) ≤ dist (γ₁ : ℂ) (lam_map γ₁) + dist (lam_map γ₁) (γ₂ : ℂ) :=
            dist_triangle _ _ _
        _ = dist (γ₁ : ℂ) (lam_map γ₁) + dist (γ₂ : ℂ) (lam_map γ₂) := by rw [h2]
    linarith [hlam_dist γ₁, hlam_dist γ₂]
  have hcard_le : hβ₁_fin.toFinset.card ≤ N_R := by
    rw [← Set.ncard_coe_finset, hβ₁_fin.coe_toFinset]
    exact (Set.ncard_le_ncard hβ₁_sub
      (BOC.finite_inter_ball_of_sep hδ₀ hΓj_sep 0 (R - 1))).trans
      (BOC.ncard_inter_ball_le_of_sep hδ₀ hΓj_sep 0 (R - 1))
  have hβ₁_f : seqNorm (phiTrans μ (a j)) p β₁ f ≤ ENNReal.ofReal (4 * ε) := by
    let b_map : ℂ → ℂ := fun γ ↦ if hγ : γ ∈ β₁ then lam_map ⟨γ, hγ⟩ else 0
    have hpt_f : ∀ γ ∈ hβ₁_fin.toFinset,
        ENNReal.ofReal (‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)) ≤
          ENNReal.ofReal 2 * (ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) +
            ENNReal.ofReal (ε / (N_R + 1 : ℝ))) := fun γ hγ ↦ by
      have hγβ₁ : γ ∈ β₁ := hβ₁_fin.mem_toFinset.mp hγ
      have hb_eq : b_map γ = lam_map ⟨γ, hγβ₁⟩ := by simp [b_map, hγβ₁]
      have hγD' : γ ∈ D' := mem_closedBall_zero_iff.mpr (by linarith [hγβ₁.2])
      have hγR3 : γ ∈ closedBall (0 : ℂ) (R + 3) :=
        closedBall_subset_closedBall (by linarith) hγD'
      have hphi_le : Real.exp (-phiTrans μ (a j) γ) ≤ 2 * Real.exp (-ψ γ) := by
        have h1 : Real.exp (-phiTrans μ (a j) γ) ≤ (8 / 7) * Real.exp (-ψ γ) := by
          rw [← hexp_η, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hj_phi γ hγR3)).1])
        linarith [Real.exp_pos (-ψ γ)]
      have hosc : |‖f γ‖ * Real.exp (-ψ γ) - ‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))| ≤
          ε / (N_R + 1 : ℝ) := by
        rw [hb_eq]
        have hdist_lt : dist γ (lam_map ⟨γ, hγβ₁⟩) < ρ₀ :=
          (hlam_dist ⟨γ, hγβ₁⟩).trans_le hρ_le1
        exact (huc γ hγD' (lam_map ⟨γ, hγβ₁⟩) (hlam_mem ⟨γ, hγβ₁⟩).2 hdist_lt).le
      have hdiff_le : ‖f γ‖ * Real.exp (-ψ γ) ≤
          ‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ)) + ε / (N_R + 1 : ℝ) :=
        by linarith [(abs_le.mp hosc).2]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)
          ≤ ‖f γ‖ * (2 * Real.exp (-ψ γ)) := by gcongr
        _ = 2 * (‖f γ‖ * Real.exp (-ψ γ)) := by ring
        _ ≤ 2 * (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ)) + ε / (N_R + 1 : ℝ)) := by gcongr
    simp only [seqNorm, hp', ↓reduceIte]
    have hfin_f : (∑' γ : β₁, ENNReal.ofReal (‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)) ^ q) =
        ∑ γ ∈ hβ₁_fin.toFinset,
          ENNReal.ofReal (‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)) ^ q := by
      rw [tsum_subtype β₁ fun γ ↦ ENNReal.ofReal (‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)) ^ q,
        tsum_eq_sum (s := hβ₁_fin.toFinset) fun x hx ↦ by simp [hβ₁_fin.mem_toFinset.not.mp hx]]
      exact Finset.sum_congr rfl fun b hb ↦ indicator_of_mem (hβ₁_fin.mem_toFinset.mp hb) _
    rw [hfin_f]
    have hpow_le : (∑ γ ∈ hβ₁_fin.toFinset,
          ENNReal.ofReal (‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal 2 * ((∑ γ ∈ hβ₁_fin.toFinset,
          ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) ^ q) ^ (1 / q) +
          (∑ _γ ∈ hβ₁_fin.toFinset, ENNReal.ofReal (ε / (N_R + 1 : ℝ)) ^ q) ^ (1 / q)) := by
      have h1 : (∑ γ ∈ hβ₁_fin.toFinset,
          ENNReal.ofReal (‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)) ^ q) ^ (1 / q) ≤
          (∑ γ ∈ hβ₁_fin.toFinset, (ENNReal.ofReal 2 *
            (ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) +
              ENNReal.ofReal (ε / (N_R + 1 : ℝ)))) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun γ hγ ↦
          ENNReal.rpow_le_rpow (hpt_f γ hγ) hq0.le) (by positivity)
      have h2 : (∑ γ ∈ hβ₁_fin.toFinset, (ENNReal.ofReal 2 *
            (ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) +
              ENNReal.ofReal (ε / (N_R + 1 : ℝ)))) ^ q) ^ (1 / q) =
          ENNReal.ofReal 2 * (∑ γ ∈ hβ₁_fin.toFinset,
            (ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) +
              ENNReal.ofReal (ε / (N_R + 1 : ℝ))) ^ q) ^ (1 / q) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← Finset.mul_sum,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      exact h1.trans (h2.trans_le (by gcongr; exact ENNReal.Lp_add_le _ _ _ hq))
    have hterm1 : (∑ γ ∈ hβ₁_fin.toFinset,
          ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal ε := by
      have hsum_lam : (∑ γ ∈ hβ₁_fin.toFinset,
          ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) ^ q) ≤
          ∑' l : Λ, ENNReal.ofReal (‖f l‖ * Real.exp (-ψ l)) ^ q := by
        let emb : hβ₁_fin.toFinset → Λ := fun γ ↦
          ⟨b_map γ.1, by
            have hγβ₁ := hβ₁_fin.mem_toFinset.mp γ.2
            have hb : b_map γ.1 = lam_map ⟨γ.1, hγβ₁⟩ := by simp [b_map, hγβ₁]
            rw [hb]
            exact (hlam_mem ⟨γ.1, hγβ₁⟩).1⟩
        have hemb_inj : Function.Injective emb := by
          intro x y heq
          have hxβ₁ := hβ₁_fin.mem_toFinset.mp x.2
          have hyβ₁ := hβ₁_fin.mem_toFinset.mp y.2
          have hx_eq : b_map x.1 = lam_map ⟨x.1, hxβ₁⟩ := by simp [b_map, hxβ₁]
          have hy_eq : b_map y.1 = lam_map ⟨y.1, hyβ₁⟩ := by simp [b_map, hyβ₁]
          have heq' : lam_map ⟨x.1, hxβ₁⟩ = lam_map ⟨y.1, hyβ₁⟩ := by
            rw [← hx_eq, ← hy_eq]
            exact congrArg Subtype.val heq
          exact Subtype.ext (congrArg (Subtype.val : β₁ → ℂ) (hlam_inj heq'))
        calc (∑ γ ∈ hβ₁_fin.toFinset,
              ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) ^ q)
            = ∑ γ : hβ₁_fin.toFinset,
                ENNReal.ofReal (‖f (emb γ)‖ * Real.exp (-ψ (emb γ))) ^ q := by
              rw [← Finset.sum_coe_sort hβ₁_fin.toFinset]
          _ = ∑' γ : hβ₁_fin.toFinset,
                ENNReal.ofReal (‖f (emb γ)‖ * Real.exp (-ψ (emb γ))) ^ q :=
              (tsum_fintype _).symm
          _ ≤ ∑' l : Λ, ENNReal.ofReal (‖f l‖ * Real.exp (-ψ l)) ^ q :=
              tsum_comp_le_tsum_of_injective hemb_inj
                (fun l : Λ ↦ ENNReal.ofReal (‖f l‖ * Real.exp (-ψ l)) ^ q)
      calc (∑ γ ∈ hβ₁_fin.toFinset,
            ENNReal.ofReal (‖f (b_map γ)‖ * Real.exp (-ψ (b_map γ))) ^ q) ^ (1 / q)
          ≤ (∑' l : Λ, ENNReal.ofReal (‖f l‖ * Real.exp (-ψ l)) ^ q) ^ (1 / q) :=
            ENNReal.rpow_le_rpow hsum_lam (by positivity)
        _ = seqNorm ψ p Λ f := by simp only [seqNorm, hp', ↓reduceIte]; rfl
        _ ≤ ENNReal.ofReal ε := hlt.le
    have hterm2 : (∑ _γ ∈ hβ₁_fin.toFinset, ENNReal.ofReal (ε / (N_R + 1 : ℝ)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal ε := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hq0.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard_rpow : (hβ₁_fin.toFinset.card : ℝ) ^ (1 / q) ≤ (N_R + 1 : ℝ) := by
        rcases Nat.eq_zero_or_pos hβ₁_fin.toFinset.card with hc0 | hc_pos
        · rw [hc0, Nat.cast_zero, Real.zero_rpow (by positivity)]; positivity
        · have h1 : (1 : ℝ) ≤ hβ₁_fin.toFinset.card := by exact_mod_cast hc_pos
          have h2 := Real.rpow_le_self_of_one_le h1 (div_le_one_of_le₀ hq hq0.le)
          have h3 : (hβ₁_fin.toFinset.card : ℝ) ≤ N_R := by exact_mod_cast hcard_le
          linarith
      calc (hβ₁_fin.toFinset.card : ℝ) ^ (1 / q) * (ε / (N_R + 1 : ℝ))
          ≤ (N_R + 1 : ℝ) * (ε / (N_R + 1 : ℝ)) := by gcongr
        _ = ε := mul_div_cancel₀ _ (by positivity)
    calc (∑ γ ∈ hβ₁_fin.toFinset,
          ENNReal.ofReal (‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)) ^ q) ^ (1 / q)
        ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ε + ENNReal.ofReal ε) :=
          hpow_le.trans (by gcongr)
      _ = ENNReal.ofReal (4 * ε) := by
          rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hsub_β₁ : seqNorm (phiTrans μ (a j)) p β₁ g ≤
      seqNorm (phiTrans μ (a j)) p β₁ f + seqNorm (phiTrans μ (a j)) p β₁ u_tilde := by
    have heq_s : seqNorm (phiTrans μ (a j)) p β₁ g =
        seqNorm (phiTrans μ (a j)) p β₁ (fun z ↦ f z - u_tilde z) := by
      simp only [seqNorm, hp', ↓reduceIte]
      congr 1
      refine tsum_congr fun ⟨γ, hγ⟩ ↦ ?_
      have hγR1 : ‖γ‖ ≤ R - 1 := by linarith [hγ.2]
      rw [hu_tilde_eq γ hγR1]
      ring_nf
    rw [heq_s]
    exact seqNorm_sub_le_finset hp hp' hβ₁_fin f u_tilde
  calc seqNorm (phiTrans μ (a j)) p β₁ g
      ≤ seqNorm (phiTrans μ (a j)) p β₁ f + seqNorm (phiTrans μ (a j)) p β₁ u_tilde := hsub_β₁
    _ ≤ ENNReal.ofReal (4 * ε) + ENNReal.ofReal (2 * C_loc * C_A' * C_χ * ε) :=
        add_le_add hβ₁_f hβ₁_u
    _ = ENNReal.ofReal ((4 + 2 * C_loc * C_A' * C_χ) * ε) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma lemma3_finite_unit {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {a : ℕ → ℂ}
    {Γ : Set ℂ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hsep : ∀ u ∈ Γ, ∀ v ∈ Γ, u ≠ v → δ₀ ≤ dist u v)
    {C₀ : ℝ≥0} (hC₀ : ∀ j : ℕ, ∀ g : ℂ → ℂ, MemFock (phiTrans μ (a j)) p g →
      fockNorm (phiTrans μ (a j)) p g ≤ C₀ * seqNorm (phiTrans μ (a j)) p ((· - a j) '' Γ) g)
    {Λ : Set ℂ} {ψ : ℂ → ℝ} (hΓ_conv : TendstoCompactwise (fun j ↦ (· - a j) '' Γ) Λ)
    (hφ_conv : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℂ → ℂ, MemFock ψ p f → fockNorm ψ p f = 1 →
      ENNReal.ofReal ε ≤ seqNorm ψ p Λ f := by
  classical
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨C_A, hA⟩ := theoremA m M hφ.hm hφ.hmM
  obtain ⟨C_loc₀, hloc⟩ := plancherel_polya_local M δ₀ hM hδ₀ hp hp'
  obtain ⟨B₀, hB₀, hderiv_β0⟩ := cutProfile_deriv_bounds
  have hderiv_β : ∀ s : ℝ, |deriv (BOC.cutProfile 0 1) s| ≤ B₀ :=
    fun s ↦ abs_le.mpr ⟨(hderiv_β0 s).1, (hderiv_β0 s).2.trans hB₀⟩
  set C_A' : ℝ := max (C_A : ℝ) 1
  set C_loc : ℝ := max (C_loc₀ : ℝ) 1
  set C_χ : ℝ := max B₀ 1
  have hCA_pos : 0 < C_A' := by positivity
  have hCloc_pos : 0 < C_loc := by positivity
  have hCχ_pos : 0 < C_χ := by positivity
  set ε : ℝ := min (1 / 4) (min (1 / (16 * C_A' * C_χ))
    (1 / (4 * ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A' * C_χ)))))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun f hf hf_one ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hε14 : ε ≤ 1 / 4 := min_le_left _ _
  have hεA : 16 * C_A' * C_χ * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (16 * C_A' * C_χ) := (min_le_right _ _).trans (min_le_left _ _)
    calc 16 * C_A' * C_χ * ε ≤ 16 * C_A' * C_χ * (1 / (16 * C_A' * C_χ)) := by gcongr
      _ = 1 := by field_simp
  have hεC : ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A' * C_χ)) * ε ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A' * C_χ))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A' * C_χ)) * ε
        ≤ ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A' * C_χ)) *
            (1 / (4 * ((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A' * C_χ)))) := by gcongr
      _ = 1 / 4 := by field_simp
  obtain ⟨ν, hψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ hφ_conv
  let Ff : ℂ → ℝ≥0∞ := fun z ↦ ‖f z * (Real.exp (-ψ z) : ℂ)‖ₑ ^ q
  have hFf_meas : Measurable Ff :=
    ((continuous_eNorm.comp (hf.1.continuous.mul
      (continuous_ofReal.comp hψ.subharmonic.continuous.neg.rexp))).measurable).pow_const q
  have hFf_aesm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) volume :=
    (hf.1.continuous.mul (Complex.continuous_ofReal.comp
      hψ.subharmonic.continuous.neg.rexp)).aestronglyMeasurable
  have hFf_tot : ∫⁻ z, Ff z = 1 := by
    have h1 := hf_one
    simp only [fockNorm, hp', ↓reduceIte] at h1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFf_aesm] at h1
    have hpow := congrArg (· ^ q) h1
    rw [one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
    exact hpow
  have hFf_sup : (⨆ n : ℕ, ∫⁻ z in ball (0 : ℂ) n, Ff z) = 1 := by
    have heq : (fun z ↦ ⨆ n : ℕ, (ball (0 : ℂ) n).indicator Ff z) = Ff := by
      ext z
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ z) (le_iSup_of_le N ?_)
      rw [indicator_of_mem (mem_ball_zero_iff.mpr hN)]
    have hmono : Monotone fun n : ℕ ↦ (ball (0 : ℂ) n).indicator Ff := fun m n hmn z ↦
      indicator_le_indicator_of_subset (ball_subset_ball (by exact_mod_cast hmn))
        (fun _ ↦ bot_le) z
    simp_rw [← lintegral_indicator measurableSet_ball]
    rw [← lintegral_iSup (fun _ ↦ hFf_meas.indicator measurableSet_ball) hmono, heq, hFf_tot]
  have hlt1 : ENNReal.ofReal (1 - ε ^ q) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    have : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
    linarith
  obtain ⟨N₀, hN₀⟩ := lt_iSup_iff.mp (hlt1.trans_eq hFf_sup.symm)
  set R : ℝ := max (N₀ : ℝ) 4 + 4
  have hR4 : 4 < R := by dsimp [R]; linarith [le_max_right (N₀ : ℝ) 4]
  have hball_sub : ball (0 : ℂ) N₀ ⊆ ball (0 : ℂ) (R - 3) :=
    ball_subset_ball (by dsimp [R]; linarith [le_max_left (N₀ : ℝ) 4])
  have hball_int : ENNReal.ofReal (1 - ε ^ q) < ∫⁻ z in ball (0 : ℂ) (R - 3), Ff z :=
    hN₀.trans_le (lintegral_mono_set hball_sub)
  have hsplit : (∫⁻ z in ball (0 : ℂ) (R - 3), Ff z) +
      (∫⁻ z in (ball (0 : ℂ) (R - 3))ᶜ, Ff z) = 1 := by
    rw [← lintegral_add_compl Ff (measurableSet_ball (x := (0 : ℂ)) (ε := R - 3))] at hFf_tot
    exact hFf_tot
  have hout_lt : (∫⁻ z in (ball (0 : ℂ) (R - 3))ᶜ, Ff z) < ENNReal.ofReal (ε ^ q) := by
    have hsum_eq : ENNReal.ofReal (1 - ε ^ q) + ENNReal.ofReal (ε ^ q) = 1 := by
      have hεq_le : ε ^ q ≤ 1 := Real.rpow_le_one hε.le (by linarith) hq0.le
      rw [← ENNReal.ofReal_add (by linarith) (by positivity), sub_add_cancel, ENNReal.ofReal_one]
    by_contra hge
    push Not at hge
    have : (1 : ℝ≥0∞) < 1 := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - ε ^ q) + ENNReal.ofReal (ε ^ q) := hsum_eq.symm
        _ < (∫⁻ z in ball (0 : ℂ) (R - 3), Ff z) +
              (∫⁻ z in (ball (0 : ℂ) (R - 3))ᶜ, Ff z) := by
            exact ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hball_int hge
        _ = 1 := hsplit
    exact lt_irrefl 1 this
  have hout_lp : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
      (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) ≤ ENNReal.ofReal ε := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFf_aesm.restrict]
    have hpow := ENNReal.rpow_le_rpow hout_lt.le (one_div_nonneg.mpr hq0.le)
    rwa [← ENNReal.ofReal_rpow_of_nonneg hε.le hq0.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hpow
  have hin_lp : ENNReal.ofReal (1 - ε) ≤
      eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p (volume.restrict (ball (0 : ℂ) (R - 1))) := by
    have hsub1 : ball (0 : ℂ) (R - 3) ⊆ ball (0 : ℂ) (R - 1) := ball_subset_ball (by linarith)
    have h1 := (hball_int.le).trans (lintegral_mono_set hsub1)
    have hpow := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hq0.le)
    have h1m : 0 ≤ 1 - ε ^ q := sub_nonneg.mpr (Real.rpow_le_one hε.le (by linarith) hq0.le)
    rw [ENNReal.ofReal_rpow_of_nonneg h1m (one_div_nonneg.mpr hq0.le)] at hpow
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFf_aesm.restrict]
    exact (ENNReal.ofReal_le_ofReal (rpow_sub_one_le_one_sub_rpow hε.le (by linarith) hq)).trans
      hpow
  set η : ℝ := Real.log (8 / 7)
  have hη_pos : 0 < η := Real.log_pos (by norm_num)
  have hexp_η : Real.exp η = 8 / 7 := Real.exp_log (by norm_num)
  have hexp_neg_η : Real.exp (-η) = 7 / 8 := by rw [Real.exp_neg, hexp_η]; norm_num
  set D' : Set ℂ := closedBall (0 : ℂ) (R - 1)
  set N_R : ℕ := ⌊(2 * (R - 1) / δ₀ + 1) ^ 2⌋₊
  have hf_cont : Continuous (fun z : ℂ ↦ ‖f z‖ * Real.exp (-ψ z)) :=
    hf.1.continuous.norm.mul hψ.subharmonic.continuous.neg.rexp
  obtain ⟨ρ₀, hρ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) (R - 1)).uniformContinuousOn_of_continuous hf_cont.continuousOn)
    (ε / (N_R + 1 : ℝ)) (by positivity)
  set ρ : ℝ := min ρ₀ (min (δ₀ / 3) (1 / 2))
  have hρ_pos : 0 < ρ := lt_min hρ₀ (lt_min (by positivity) (by norm_num))
  have h_unif_R3 : ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) (R + 3),
      |phiTrans μ (a j) z - ψ z| ≤ η := by
    have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hφ_conv)
      (closedBall (0 : ℂ) (R + 3)) (isCompact_closedBall 0 _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu η hη_pos] with j hj z hz
    simpa only [Real.dist_eq, abs_sub_comm] using (hj z hz).le
  have h_conv_D' : ∀ᶠ j in atTop,
      frechetDist (((· - a j) '' Γ ∩ D') ∪ frontier D') ((Λ ∩ D') ∪ frontier D') <
        ENNReal.ofReal ρ :=
    (ENNReal.tendsto_nhds_zero.mp (hΓ_conv D' (isCompact_closedBall 0 _))
      (ENNReal.ofReal (ρ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hρ_pos))).mono fun _ hj ↦
      hj.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr (half_lt_self hρ_pos))
  obtain ⟨j, hj_phi, hj_frechet⟩ := (h_unif_R3.and h_conv_D').exists
  let χ : ℂ → ℝ := fun z ↦ BOC.cutProfile ((R - 1) ^ 2) (R ^ 2) (‖z‖ ^ 2)
  obtain ⟨hχ_cd, hχ_mem, hχ_one, hχ_zero, hdχ_in, hdχ_out, hdχ_bd⟩ :=
    radialCutoff_props (by linarith : 2 < R) hB₀ hderiv_β
  let h : ℂ → ℂ := fun z ↦ (χ z : ℂ) * f z
  let F : ℂ → ℂ := fun z ↦ f z * dbar (BOC.cplx χ) z
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h :=
    (Complex.ofRealCLM.contDiff.comp hχ_cd).mul
      ((hf.1.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ)
  have hF_meas : AEStronglyMeasurable F volume :=
    (hf.1.continuous.mul (BOC.continuousOn_dbar isOpen_univ
      ((BOC.contDiff_cplx hχ_cd).contDiffOn.of_le (by norm_num)) |> continuousOn_univ.mp))
      |>.aestronglyMeasurable
  have hF_pt : ∀ z, ‖F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)‖ₑ ≤
      ‖((C_χ * (8 / 7) : ℝ) : ℂ) *
        ((ball (0 : ℂ) (R - 3))ᶜ.indicator (fun w ↦ f w * (Real.exp (-ψ w) : ℂ)) z)‖ₑ := by
    intro z
    by_cases hz_in : ‖z‖ < R - 1
    · dsimp only [F]
      rw [show dbar (BOC.cplx χ) z = 0 from hdχ_in z hz_in]
      simp
    · by_cases hz_out : R < ‖z‖
      · dsimp only [F]
        rw [show dbar (BOC.cplx χ) z = 0 from hdχ_out z hz_out]
        simp
      · push Not at hz_in hz_out
        have hzR3 : z ∈ (ball (0 : ℂ) (R - 3))ᶜ := by
          simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt]; linarith
        have hz_ball : z ∈ closedBall (0 : ℂ) (R + 3) := by
          rw [mem_closedBall, dist_zero_right]; linarith
        rw [indicator_of_mem hzR3, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hphi_le : Real.exp (-phiTrans μ (a j) z) ≤ (8 / 7) * Real.exp (-ψ z) := by
          rw [← hexp_η, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hj_phi z hz_ball)).1])
        simp only [F, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          abs_of_pos hCχ_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
        calc ‖f z‖ * ‖dbar (BOC.cplx χ) z‖ * Real.exp (-phiTrans μ (a j) z)
            ≤ ‖f z‖ * B₀ * ((8 / 7) * Real.exp (-ψ z)) := by
              gcongr; exact hdχ_bd z
          _ ≤ ‖f z‖ * C_χ * ((8 / 7) * Real.exp (-ψ z)) := by
              gcongr; exact le_max_left _ _
          _ = C_χ * (8 / 7) * (‖f z‖ * Real.exp (-ψ z)) := by ring
  have hphi_j := (phiTrans_isBoundedLapWeight hφ (a j)).subharmonic.continuous
  have hF_phi_aesm : AEStronglyMeasurable
      (fun z ↦ F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) volume :=
    hF_meas.mul (Complex.continuous_ofReal.comp hphi_j.neg.rexp).aestronglyMeasurable
  have hF_norm : eLpNorm (fun z ↦ F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume ≤
      ENNReal.ofReal (2 * C_χ * ε) := by
    have h1 := eLpNorm_mono_eNorm_ae (p := p) hF_phi_aesm (ae_of_all _ hF_pt)
    have hsm : (fun z ↦ ((C_χ * (8 / 7) : ℝ) : ℂ) *
        ((ball (0 : ℂ) (R - 3))ᶜ.indicator (fun w ↦ f w * (Real.exp (-ψ w) : ℂ)) z)) =
        ((C_χ * (8 / 7) : ℝ) : ℂ) •
          ((ball (0 : ℂ) (R - 3))ᶜ.indicator (fun w ↦ f w * (Real.exp (-ψ w) : ℂ))) := by
      ext z; simp [smul_eq_mul]
    rw [hsm, eLpNorm_const_smul,
      eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_ball (x := (0 : ℂ)) (ε := R - 3)).compl.nullMeasurableSet]
      at h1
    have hnorm_c : ‖((C_χ * (8 / 7) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (C_χ * (8 / 7)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_c] at h1
    calc eLpNorm (fun z ↦ F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume
        ≤ ENNReal.ofReal (C_χ * (8 / 7)) * eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
            (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) := h1
      _ ≤ ENNReal.ofReal (C_χ * (8 / 7)) * ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal (C_χ * (8 / 7) * ε) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * C_χ * ε) := ENNReal.ofReal_le_ofReal (by
          have : 0 ≤ C_χ * ε := mul_nonneg hCχ_pos.le hε.le
          nlinarith)
  have hF_lt_top : eLpNorm (fun z ↦ F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume < ∞ :=
    hF_norm.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨u, hu_sol, hu_norm⟩ := hA (phiTrans μ (a j)) (translateMeasure μ (a j))
    (phiTrans_isBoundedLapWeight hφ (a j)) p hp F hF_meas hF_lt_top
  have hh_sol : BOC.IsWeakDbarSol univ h F := by
    refine (BOC.isWeakDbarSol_of_contDiffOn isOpen_univ
      (hh_cd.of_le (by norm_num)).contDiffOn).congr isOpen_univ fun z _ ↦ ?_
    dsimp only [h, F]
    rw [BOC.dbar_mul (f := fun w ↦ (χ w : ℂ)) (g := f)
      ((Complex.ofRealCLM.contDiff.comp hχ_cd).differentiable (by simp) z)
      ((hf.1 z).restrictScalars ℝ), BOC.dbar_eq_zero_of_differentiableAt (hf.1 z),
      mul_zero, add_zero]
    exact mul_comm _ _
  have hdiff_sol : BOC.IsWeakDbarSol univ (h - u) 0 := by
    simpa only [sub_self] using hh_sol.sub ((isWeakDbarSol_iff_boc _ _ _).mp hu_sol)
  obtain ⟨g, hg_diff_on, hg_ae⟩ := hdiff_sol.exists_holomorphic isOpen_univ
  have hg_diff : Differentiable ℂ g := differentiableOn_univ.mp hg_diff_on
  rw [Measure.restrict_univ] at hg_ae
  let u_tilde : ℂ → ℂ := fun z ↦ h z - g z
  have hu_tilde_ae : u_tilde =ᵐ[volume] u := by
    filter_upwards [hg_ae] with z hz
    dsimp only [u_tilde]
    rw [← hz, Pi.sub_apply]; ring
  have hu_tilde_norm : eLpNorm (fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
      volume ≤ ENNReal.ofReal (2 * C_A' * C_χ * ε) := by
    have heq : (fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) =ᵐ[volume]
        fun z ↦ u z * (Real.exp (-phiTrans μ (a j) z) : ℂ) :=
      hu_tilde_ae.mono fun z hz ↦ by dsimp only; rw [hz]
    rw [eLpNorm_congr_ae heq]
    calc eLpNorm (fun z ↦ u z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume
        ≤ (C_A : ℝ≥0∞) * eLpNorm (fun z ↦ F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume :=
          hu_norm
      _ ≤ ENNReal.ofReal C_A' * ENNReal.ofReal (2 * C_χ * ε) := by
          gcongr
          · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = ENNReal.ofReal (2 * C_A' * C_χ * ε) := by
          rw [← ENNReal.ofReal_mul hCA_pos.le]; congr 1; ring
  have hg_mem : MemFock (phiTrans μ (a j)) p g := by
    refine ⟨hg_diff, ?_⟩
    have heq : (fun z ↦ g z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) =
        (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) +
        (fun z ↦ (-u_tilde z) * (Real.exp (-phiTrans μ (a j) z) : ℂ)) := by
      ext z; simp [u_tilde]; ring
    have hh_int : eLpNorm (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume < ∞ := by
      have hhc : Continuous (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) :=
        hh_cd.continuous.mul (continuous_ofReal.comp hphi_j.neg.rexp)
      have hh_supp : HasCompactSupport (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
          fun z hz ↦ ?_
        by_contra hzR
        rw [mem_closedBall, dist_zero_right, not_le] at hzR
        rw [Function.mem_support] at hz
        dsimp only [h] at hz
        rw [show χ z = 0 from hχ_zero z hzR.le] at hz
        simp at hz
      have hh_memLp : MemLp (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume :=
        hhc.memLp_of_hasCompactSupport hh_supp
      exact hh_memLp.eLpNorm_lt_top
    have hu_int : eLpNorm (fun z ↦ (-u_tilde z) * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
        volume < ∞ := by
      have heq_neg : (fun z ↦ (-u_tilde z) * (Real.exp (-phiTrans μ (a j) z) : ℂ)) =
          -(fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) := by
        ext z; simp only [Pi.neg_apply, neg_mul]
      rw [heq_neg, eLpNorm_neg]
      exact hu_tilde_norm.trans_lt ENNReal.ofReal_lt_top
    simp only [fockNorm, hp', ↓reduceIte]
    rw [heq]
    exact (eLpNorm_add_le hp).trans_lt (ENNReal.add_lt_top.mpr ⟨hh_int, hu_int⟩)
  have hg_low : ENNReal.ofReal (1 / 2) ≤ fockNorm (phiTrans μ (a j)) p g := by
    have heq_on : ∀ z ∈ ball (0 : ℂ) (R - 1), h z = f z := fun z hz ↦ by
      dsimp only [h]
      rw [show χ z = 1 from hχ_one z (mem_ball_zero_iff.mp hz).le]
      simp
    have htri_lp : eLpNorm (fun z ↦ f z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
          (volume.restrict (ball (0 : ℂ) (R - 1))) ≤
        fockNorm (phiTrans μ (a j)) p g + ENNReal.ofReal (2 * C_A' * C_χ * ε) := by
      have hcongr : EqOn (fun z ↦ f z * (Real.exp (-phiTrans μ (a j) z) : ℂ))
          ((fun z ↦ g z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) +
            (fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)))
          (ball (0 : ℂ) (R - 1)) := fun z hz ↦ by
        simp only [Pi.add_apply, u_tilde, heq_on z hz]; ring
      have h1 := eLpNorm_congr_ae (p := p)
        (ae_restrict_of_forall_mem (μ := volume) measurableSet_ball hcongr)
      rw [h1]
      refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
      · simp only [fockNorm, hp', ↓reduceIte]
        exact eLpNorm_mono_measure _ Measure.restrict_le_self
      · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hu_tilde_norm
    have hlow_f : ENNReal.ofReal (7 / 8 * (1 - ε)) ≤
        eLpNorm (fun z ↦ f z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
          (volume.restrict (ball (0 : ℂ) (R - 1))) := by
      have hpt_f : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) (R - 1))),
          ‖((7 / 8 : ℝ) : ℂ) * (f z * (Real.exp (-ψ z) : ℂ))‖ₑ ≤
            ‖f z * (Real.exp (-phiTrans μ (a j) z) : ℂ)‖ₑ := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        have hz_ball : z ∈ closedBall (0 : ℂ) (R + 3) := by
          rw [mem_ball, dist_zero_right] at hz
          rw [mem_closedBall, dist_zero_right]; linarith
        rw [← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have h78 : (7 / 8 : ℝ) * Real.exp (-ψ z) ≤ Real.exp (-phiTrans μ (a j) z) := by
          rw [← hexp_neg_η, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hj_phi z hz_ball)).2])
        simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        norm_num
        calc (7 / 8 : ℝ) * (‖f z‖ * Real.exp (-ψ z))
            = ‖f z‖ * ((7 / 8 : ℝ) * Real.exp (-ψ z)) := by ring
          _ ≤ ‖f z‖ * Real.exp (-phiTrans μ (a j) z) := by gcongr
      have hf_meas : AEStronglyMeasurable
          (fun z ↦ ((7 / 8 : ℝ) : ℂ) * (f z * (Real.exp (-ψ z) : ℂ)))
          (volume.restrict (ball (0 : ℂ) (R - 1))) :=
        (continuous_const.mul (hf.1.continuous.mul
          (Complex.continuous_ofReal.comp hψ.subharmonic.continuous.neg.rexp))).aestronglyMeasurable
      have h2 := eLpNorm_mono_eNorm_ae (p := p) hf_meas hpt_f
      have hsm : (fun z ↦ ((7 / 8 : ℝ) : ℂ) * (f z * (Real.exp (-ψ z) : ℂ))) =
          ((7 / 8 : ℝ) : ℂ) • (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) := by ext z; simp [smul_eq_mul]
      rw [hsm, eLpNorm_const_smul] at h2
      have h78_e : ‖((7 / 8 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (7 / 8) := by
        rw [← ofReal_norm, Complex.norm_real]; norm_num
      rw [h78_e] at h2
      calc ENNReal.ofReal (7 / 8 * (1 - ε))
          = ENNReal.ofReal (7 / 8) * ENNReal.ofReal (1 - ε) := ENNReal.ofReal_mul (by norm_num)
        _ ≤ ENNReal.ofReal (7 / 8) *
              eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
                (volume.restrict (ball (0 : ℂ) (R - 1))) := by gcongr
        _ ≤ _ := h2
    have hdiff_le : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (2 * C_A' * C_χ * ε) ≤
        ENNReal.ofReal (7 / 8 * (1 - ε)) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 2 * C_A' * C_χ * ε ≤ 1 / 8 := by linarith [hεA]
      linarith
    have hsum_le : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (2 * C_A' * C_χ * ε) ≤
        fockNorm (phiTrans μ (a j)) p g + ENNReal.ofReal (2 * C_A' * C_χ * ε) :=
      hdiff_le.trans (hlow_f.trans htri_lp)
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum_le
  let Γj : Set ℂ := (· - a j) '' Γ
  have hΓj_sep : ∀ u ∈ Γj, ∀ v ∈ Γj, u ≠ v → δ₀ ≤ dist u v := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h ↦ huv (by rw [h])
    simpa [dist_sub_right] using hsep u hu v hv huv'
  let β₁ : Set ℂ := {γ ∈ Γj | ‖γ‖ ≤ R - 2}
  let β₂ : Set ℂ := {γ ∈ Γj | R - 2 < ‖γ‖ ∧ ‖γ‖ < R + 1}
  let β₃ : Set ℂ := {γ ∈ Γj | R + 1 ≤ ‖γ‖}
  have hΓj_eq : Γj = (β₁ ∪ β₂) ∪ β₃ := by
    ext γ
    simp only [mem_union, mem_ofPred_eq, β₁, β₂, β₃]
    constructor
    · intro hγ
      rcases le_or_gt ‖γ‖ (R - 2) with h1 | h1
      · exact Or.inl (Or.inl ⟨hγ, h1⟩)
      · rcases lt_or_ge ‖γ‖ (R + 1) with h2 | h2
        · exact Or.inl (Or.inr ⟨hγ, h1, h2⟩)
        · exact Or.inr ⟨hγ, h2⟩
    · rintro ((⟨hγ, _⟩ | ⟨hγ, _⟩) | ⟨hγ, _⟩) <;> exact hγ
  have hβ₃_norm : seqNorm (phiTrans μ (a j)) p β₃ g ≤
      ENNReal.ofReal (2 * C_loc * C_A' * C_χ * ε) := by
    have hU₃ : (⋃ γ ∈ β₃, ball γ 1) ⊆ {z : ℂ | R < ‖z‖} := by
      refine iUnion₂_subset fun γ hγ z hz ↦ ?_
      rw [mem_ball, dist_eq_norm] at hz
      have htri : ‖γ‖ ≤ ‖z‖ + ‖z - γ‖ := by
        rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' γ z
      have hγR : R + 1 ≤ ‖γ‖ := hγ.2
      change R < ‖z‖
      linarith
    have hu_diff₃ : DifferentiableOn ℂ u_tilde (⋃ γ ∈ β₃, ball γ 1) := by
      refine (hg_diff.neg.differentiableOn).congr fun z hz ↦ ?_
      have hzR : R ≤ ‖z‖ := le_of_lt (hU₃ hz)
      dsimp only [u_tilde, h]
      rw [show χ z = 0 from hχ_zero z hzR]
      simp
    have hseq_eq : seqNorm (phiTrans μ (a j)) p β₃ g = seqNorm (phiTrans μ (a j)) p β₃ u_tilde := by
      simp only [seqNorm, hp', ↓reduceIte]
      congr 1
      refine tsum_congr fun ⟨γ, hγ⟩ ↦ ?_
      have hγR : R ≤ ‖γ‖ := by linarith [hγ.2]
      dsimp only [u_tilde, h]
      rw [show χ γ = 0 from hχ_zero γ hγR]
      simp
    rw [hseq_eq]
    have hpp := hloc (phiTrans μ (a j)) (translateMeasure μ (a j)) m
      (phiTrans_isBoundedLapWeight hφ (a j)) β₃ (fun u hu v hv ↦ hΓj_sep u hu.1 v hv.1)
      u_tilde hu_diff₃
    calc seqNorm (phiTrans μ (a j)) p β₃ u_tilde
        ≤ C_loc₀ * eLpNorm (fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
            (volume.restrict (⋃ γ ∈ β₃, ball γ 1)) := hpp
      _ ≤ ENNReal.ofReal C_loc *
            eLpNorm (fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p volume := by
          gcongr
          · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          · exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal C_loc * ENNReal.ofReal (2 * C_A' * C_χ * ε) := by gcongr
      _ = ENNReal.ofReal (2 * C_loc * C_A' * C_χ * ε) := by
          rw [← ENNReal.ofReal_mul hCloc_pos.le]; congr 1; ring
  have hβ₂_norm : seqNorm (phiTrans μ (a j)) p β₂ g ≤
      ENNReal.ofReal (C_loc * (2 + 2 * C_A' * C_χ) * ε) := by
    set U₂ : Set ℂ := ⋃ γ ∈ β₂, ball γ 1
    have hU₂_sub1 : U₂ ⊆ (ball (0 : ℂ) (R - 3))ᶜ := by
      refine iUnion₂_subset fun γ hγ z hz ↦ ?_
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt]
      have htri : ‖γ‖ ≤ ‖z‖ + ‖z - γ‖ := by
        rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' γ z
      linarith [hγ.2.1]
    have hU₂_sub2 : U₂ ⊆ closedBall (0 : ℂ) (R + 3) := by
      refine iUnion₂_subset fun γ hγ z hz ↦ ?_
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_closedBall, dist_zero_right]
      have htri : ‖z‖ ≤ ‖γ‖ + ‖z - γ‖ := norm_le_norm_add_norm_sub' _ _
      linarith [hγ.2.2]
    have hpp := hloc (phiTrans μ (a j)) (translateMeasure μ (a j)) m
      (phiTrans_isBoundedLapWeight hφ (a j)) β₂ (fun u hu v hv ↦ hΓj_sep u hu.1 v hv.1)
      g hg_diff.differentiableOn
    have heq_g : (fun z ↦ g z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) =
        (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) +
          (fun z ↦ (-u_tilde z) * (Real.exp (-phiTrans μ (a j) z) : ℂ)) := by
      ext z; simp [u_tilde]; ring
    have hh_pt : ∀ᵐ z ∂(volume.restrict U₂),
        ‖h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)‖ₑ ≤
          ‖(2 : ℂ) * (f z * (Real.exp (-ψ z) : ℂ))‖ₑ := by
      filter_upwards [ae_restrict_mem ((isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet)]
        with z hz
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hphi_le : Real.exp (-phiTrans μ (a j) z) ≤ 2 * Real.exp (-ψ z) := by
        have h1 : Real.exp (-phiTrans μ (a j) z) ≤ (8 / 7) * Real.exp (-ψ z) := by
          rw [← hexp_η, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hj_phi z (hU₂_sub2 hz))).1])
        linarith [Real.exp_pos (-ψ z)]
      simp only [h, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_ofNat]
      have hχ_le1 : |χ z| ≤ 1 := by
        rw [abs_of_nonneg (hχ_mem z).1]; exact (hχ_mem z).2
      calc |χ z| * ‖f z‖ * Real.exp (-phiTrans μ (a j) z)
          ≤ 1 * ‖f z‖ * (2 * Real.exp (-ψ z)) := by gcongr
        _ = 2 * (‖f z‖ * Real.exp (-ψ z)) := by ring
    have hh_meas : AEStronglyMeasurable (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ))
        (volume.restrict U₂) :=
      (hh_cd.continuous.mul (Complex.continuous_ofReal.comp hphi_j.neg.rexp)).aestronglyMeasurable
    have hh_lp : eLpNorm (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
        (volume.restrict U₂) ≤ ENNReal.ofReal (2 * ε) := by
      have h1 := eLpNorm_mono_eNorm_ae (p := p) hh_meas hh_pt
      have hsm : (fun z ↦ (2 : ℂ) * (f z * (Real.exp (-ψ z) : ℂ))) =
          (2 : ℂ) • (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) := by ext z; simp [smul_eq_mul]
      rw [hsm, eLpNorm_const_smul] at h1
      have h2_e : ‖(2 : ℂ)‖ₑ = ENNReal.ofReal 2 := by rw [← ofReal_norm]; norm_num
      rw [h2_e] at h1
      calc eLpNorm (fun z ↦ h z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p (volume.restrict U₂)
          ≤ ENNReal.ofReal 2 * eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
              (volume.restrict U₂) := h1
        _ ≤ ENNReal.ofReal 2 * eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p
              (volume.restrict (ball (0 : ℂ) (R - 3))ᶜ) := by gcongr
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ε := by gcongr
        _ = ENNReal.ofReal (2 * ε) := (ENNReal.ofReal_mul (by norm_num)).symm
    have hu_lp : eLpNorm (fun z ↦ (-u_tilde z) * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
        (volume.restrict U₂) ≤ ENNReal.ofReal (2 * C_A' * C_χ * ε) := by
      have heq_neg : (fun z ↦ (-u_tilde z) * (Real.exp (-phiTrans μ (a j) z) : ℂ)) =
          -(fun z ↦ u_tilde z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) := by
        ext z; simp only [Pi.neg_apply, neg_mul]
      rw [heq_neg, eLpNorm_neg]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hu_tilde_norm
    calc seqNorm (phiTrans μ (a j)) p β₂ g
        ≤ C_loc₀ * eLpNorm (fun z ↦ g z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) p
            (volume.restrict U₂) := hpp
      _ ≤ ENNReal.ofReal C_loc *
            (ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * C_A' * C_χ * ε)) := by
          gcongr
          · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          · rw [heq_g]; exact (eLpNorm_add_le hp).trans (add_le_add hh_lp hu_lp)
      _ = ENNReal.ofReal (C_loc * (2 + 2 * C_A' * C_χ) * ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hCloc_pos.le]
          congr 1; ring
  have hβ₁_norm : seqNorm (phiTrans μ (a j)) p β₁ g ≤
      ENNReal.ofReal ((4 + 2 * C_loc * C_A' * C_χ) * ε) :=
    lemma3_finite_unit_beta1 hφ hp hp' hδ₀ hloc hCA_pos hCloc_pos hCχ_pos (le_max_left _ _) hε
      hf hg_diff hlt hexp_η hj_phi hρ_pos (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
      hj_frechet huc hΓj_sep (fun z hz ↦ by
        dsimp only [u_tilde, h]
        rw [show χ z = 1 from hχ_one z hz]
        simp) hu_tilde_norm
  have hΓj_norm : seqNorm (phiTrans μ (a j)) p Γj g ≤
      ENNReal.ofReal ((4 + C_loc * (2 + 6 * C_A' * C_χ)) * ε) := by
    rw [hΓj_eq]
    calc seqNorm (phiTrans μ (a j)) p ((β₁ ∪ β₂) ∪ β₃) g
        ≤ seqNorm (phiTrans μ (a j)) p (β₁ ∪ β₂) g + seqNorm (phiTrans μ (a j)) p β₃ g :=
          seqNorm_union_le hp hp' _ _ _
      _ ≤ (seqNorm (phiTrans μ (a j)) p β₁ g + seqNorm (phiTrans μ (a j)) p β₂ g) +
            seqNorm (phiTrans μ (a j)) p β₃ g := by
          gcongr; exact seqNorm_union_le hp hp' β₁ β₂ g
      _ ≤ (ENNReal.ofReal ((4 + 2 * C_loc * C_A' * C_χ) * ε) +
            ENNReal.ofReal (C_loc * (2 + 2 * C_A' * C_χ) * ε)) +
            ENNReal.ofReal (2 * C_loc * C_A' * C_χ * ε) :=
          add_le_add (add_le_add hβ₁_norm hβ₂_norm) hβ₃_norm
      _ = ENNReal.ofReal ((4 + C_loc * (2 + 6 * C_A' * C_χ)) * ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hcontra : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) := by
    calc ENNReal.ofReal (1 / 2) ≤ fockNorm (phiTrans μ (a j)) p g := hg_low
      _ ≤ C₀ * seqNorm (phiTrans μ (a j)) p Γj g := hC₀ j g hg_mem
      _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) *
            ENNReal.ofReal ((4 + C_loc * (2 + 6 * C_A' * C_χ)) * ε) :=
          mul_le_mul' (by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by linarith)) hΓj_norm
      _ = ENNReal.ofReal (((C₀ : ℝ) + 1) * (4 + C_loc * (2 + 6 * C_A' * C_χ)) * ε) := by
          rw [← ENNReal.ofReal_mul (add_nonneg C₀.coe_nonneg zero_le_one)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hεC
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcontra
  linarith

lemma lemma3_top_unit {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {a : ℕ → ℂ} {Γ : Set ℂ}
    {C₀ : ℝ≥0} (hC₀ : ∀ j : ℕ, ∀ g : ℂ → ℂ, MemFock (phiTrans μ (a j)) ∞ g →
      fockNorm (phiTrans μ (a j)) ∞ g ≤ C₀ * seqNorm (phiTrans μ (a j)) ∞ ((· - a j) '' Γ) g)
    {Λ : Set ℂ} {ψ : ℂ → ℝ} (hΓ_conv : TendstoCompactwise (fun j ↦ (· - a j) '' Γ) Λ)
    (hφ_conv : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℂ → ℂ, MemFockZero ψ f → fockNorm ψ ∞ f = 1 →
      ENNReal.ofReal ε ≤ seqNorm ψ ∞ Λ f := by
  obtain ⟨C_A, hA⟩ := theoremA m M hφ.hm hφ.hmM
  obtain ⟨B₀, hB₀, hderiv_β0⟩ := cutProfile_deriv_bounds
  have hderiv_β : ∀ s : ℝ, |deriv (BOC.cutProfile 0 1) s| ≤ B₀ :=
    fun s ↦ abs_le.mpr ⟨(hderiv_β0 s).1, (hderiv_β0 s).2.trans hB₀⟩
  set C_A' : ℝ := max (C_A : ℝ) 1
  set C_χ : ℝ := max B₀ 1
  have hCA_pos : 0 < C_A' := by positivity
  have hCχ_pos : 0 < C_χ := by positivity
  set ε : ℝ := min (1 / 4) (min (1 / (32 * C_A' * C_χ))
    (1 / (4 * ((C₀ : ℝ) + 1) * (3 + 2 * C_A' * C_χ))))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun f hf hf_one ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hε14 : ε ≤ 1 / 4 := min_le_left _ _
  have hεA : 32 * C_A' * C_χ * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (32 * C_A' * C_χ) := (min_le_right _ _).trans (min_le_left _ _)
    calc 32 * C_A' * C_χ * ε ≤ 32 * C_A' * C_χ * (1 / (32 * C_A' * C_χ)) := by gcongr
      _ = 1 := by field_simp
  have hεC : ((C₀ : ℝ) + 1) * (3 + 2 * C_A' * C_χ) * ε ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * ((C₀ : ℝ) + 1) * (3 + 2 * C_A' * C_χ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc ((C₀ : ℝ) + 1) * (3 + 2 * C_A' * C_χ) * ε
        ≤ ((C₀ : ℝ) + 1) * (3 + 2 * C_A' * C_χ) *
            (1 / (4 * ((C₀ : ℝ) + 1) * (3 + 2 * C_A' * C_χ))) := by gcongr
      _ = 1 / 4 := by field_simp
  obtain ⟨ν, hψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ hφ_conv
  obtain ⟨K, hK, hK_bd⟩ := (hasBasis_cocompact.tendsto_left_iff.mp hf.2) (Metric.ball 0 ε)
    (Metric.ball_mem_nhds 0 hε)
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall 0
  have hR₀ : ∀ z : ℂ, R₀ < ‖z‖ → ‖f z‖ * Real.exp (-ψ z) < ε := fun z hz ↦ by
    have hzK : z ∈ Kᶜ := fun hmem ↦ by
      have := mem_closedBall_zero_iff.mp (hKR₀ hmem)
      linarith
    have h1 := mem_ball_zero_iff.mp (hK_bd hzK)
    rwa [Real.norm_of_nonneg (by positivity)] at h1
  have h34_lt : ENNReal.ofReal (3 / 4) < fockNorm ψ ∞ f := by
    rw [hf_one, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
  simp only [fockNorm, ↓reduceIte] at h34_lt
  obtain ⟨z₀, hz₀_lt_e⟩ := lt_iSup_iff.mp h34_lt
  have hz₀ : 3 / 4 < ‖f z₀‖ * Real.exp (-ψ z₀) := by
    by_contra hle
    push Not at hle
    exact hz₀_lt_e.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hz₀_lt : ‖z₀‖ ≤ R₀ := by
    by_contra hgt
    have := hR₀ z₀ (not_le.mp hgt)
    linarith
  set R : ℝ := max R₀ 3 + 2
  have hR3 : 3 < R := by dsimp [R]; linarith [le_max_right R₀ 3]
  have hz₀_ball : ‖z₀‖ < R - 1 := by dsimp [R]; linarith [le_max_left R₀ 3]
  have hfar : ∀ z, R - 1 ≤ ‖z‖ → ‖f z‖ * Real.exp (-ψ z) ≤ ε := fun z hz ↦
    (hR₀ z (by dsimp [R] at hz ⊢; linarith [le_max_left R₀ 3])).le
  set η : ℝ := Real.log (4 / 3)
  have hη_pos : 0 < η := Real.log_pos (by norm_num)
  have hexp_η : Real.exp η = 4 / 3 := Real.exp_log (by norm_num)
  have hexp_neg_η : Real.exp (-η) = 3 / 4 := by rw [Real.exp_neg, hexp_η]; norm_num
  set D'' : Set ℂ := closedBall (0 : ℂ) (R + 1)
  have hf_cont : Continuous (fun z : ℂ ↦ ‖f z‖ * Real.exp (-ψ z)) :=
    hf.1.1.continuous.norm.mul hψ.subharmonic.continuous.neg.rexp
  obtain ⟨ρ₀, hρ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous hf_cont.continuousOn)
    ε hε
  set ρ : ℝ := min ρ₀ (1 / 2)
  have hρ_pos : 0 < ρ := lt_min hρ₀ (by norm_num)
  have h_unif_D'' : ∀ᶠ j in atTop, ∀ z ∈ D'', |phiTrans μ (a j) z - ψ z| ≤ η := by
    have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hφ_conv)
      D'' (isCompact_closedBall 0 _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu η hη_pos] with j hj z hz
    simpa only [Real.dist_eq, abs_sub_comm] using (hj z hz).le
  have h_conv_D'' : ∀ᶠ j in atTop,
      frechetDist (((· - a j) '' Γ ∩ D'') ∪ frontier D'') ((Λ ∩ D'') ∪ frontier D'') <
        ENNReal.ofReal ρ :=
    (ENNReal.tendsto_nhds_zero.mp (hΓ_conv D'' (isCompact_closedBall 0 _))
      (ENNReal.ofReal (ρ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hρ_pos))).mono fun _ hj ↦
      hj.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr (half_lt_self hρ_pos))
  obtain ⟨j, hj_phi, hj_frechet⟩ := (h_unif_D''.and h_conv_D'').exists
  let χ : ℂ → ℝ := fun z ↦ BOC.cutProfile ((R - 1) ^ 2) (R ^ 2) (‖z‖ ^ 2)
  obtain ⟨hχ_cd, hχ_mem, hχ_one, hχ_zero, hdχ_in, hdχ_out, hdχ_bd⟩ :=
    radialCutoff_props (by linarith : 2 < R) hB₀ hderiv_β
  let h : ℂ → ℂ := fun z ↦ (χ z : ℂ) * f z
  let F : ℂ → ℂ := fun z ↦ f z * dbar (BOC.cplx χ) z
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h :=
    (Complex.ofRealCLM.contDiff.comp hχ_cd).mul
      ((hf.1.1.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ)
  have hF_meas : AEStronglyMeasurable F volume :=
    (hf.1.1.continuous.mul (BOC.continuousOn_dbar isOpen_univ
      ((BOC.contDiff_cplx hχ_cd).contDiffOn.of_le (by norm_num)) |> continuousOn_univ.mp))
      |>.aestronglyMeasurable
  have hphi_j := (phiTrans_isBoundedLapWeight hφ (a j)).subharmonic.continuous
  have hF_phi_aesm : AEStronglyMeasurable
      (fun z ↦ F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) volume :=
    hF_meas.mul (Complex.continuous_ofReal.comp hphi_j.neg.rexp).aestronglyMeasurable
  have hF_norm : eLpNorm (fun z ↦ F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) ∞ volume ≤
      ENNReal.ofReal (2 * C_χ * ε) := by
    rw [eLpNorm_exponent_top hF_phi_aesm, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ ?_)
    dsimp only
    by_cases hz_in : ‖z‖ < R - 1
    · dsimp only [F]; rw [show dbar (BOC.cplx χ) z = 0 from hdχ_in z hz_in]; simp
    · by_cases hz_out : R < ‖z‖
      · dsimp only [F]; rw [show dbar (BOC.cplx χ) z = 0 from hdχ_out z hz_out]; simp
      · push Not at hz_in hz_out
        have hzD'' : z ∈ D'' := by rw [mem_closedBall, dist_zero_right]; linarith
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hphi_le : Real.exp (-phiTrans μ (a j) z) ≤ (4 / 3) * Real.exp (-ψ z) := by
          rw [← hexp_η, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hj_phi z hzD'')).1])
        simp only [F, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc ‖f z‖ * ‖dbar (BOC.cplx χ) z‖ * Real.exp (-phiTrans μ (a j) z)
            ≤ ‖f z‖ * C_χ * ((4 / 3) * Real.exp (-ψ z)) := by
              gcongr; exact (hdχ_bd z).trans (le_max_left _ _)
          _ = C_χ * (4 / 3) * (‖f z‖ * Real.exp (-ψ z)) := by ring
          _ ≤ C_χ * (4 / 3) * ε := by gcongr; exact hfar z hz_in
          _ ≤ 2 * C_χ * ε := by
              have : 0 ≤ C_χ * ε := mul_nonneg hCχ_pos.le hε.le
              nlinarith
  have hF_lt_top : eLpNorm (fun z ↦ F z * (Real.exp (-phiTrans μ (a j) z) : ℂ)) ∞ volume < ∞ :=
    hF_norm.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨u, hu_sol, hu_norm⟩ := hA (phiTrans μ (a j)) (translateMeasure μ (a j))
    (phiTrans_isBoundedLapWeight hφ (a j)) ∞ le_top F hF_meas hF_lt_top
  have hh_sol : BOC.IsWeakDbarSol univ h F := by
    refine (BOC.isWeakDbarSol_of_contDiffOn isOpen_univ
      (hh_cd.of_le (by norm_num)).contDiffOn).congr isOpen_univ fun z _ ↦ ?_
    dsimp only [h, F]
    rw [BOC.dbar_mul (f := fun w ↦ (χ w : ℂ)) (g := f)
      ((Complex.ofRealCLM.contDiff.comp hχ_cd).differentiable (by simp) z)
      ((hf.1.1 z).restrictScalars ℝ), BOC.dbar_eq_zero_of_differentiableAt (hf.1.1 z),
      mul_zero, add_zero]
    exact mul_comm _ _
  have hdiff_sol : BOC.IsWeakDbarSol univ (h - u) 0 := by
    simpa only [sub_self] using hh_sol.sub ((isWeakDbarSol_iff_boc _ _ _).mp hu_sol)
  obtain ⟨g, hg_diff_on, hg_ae⟩ := hdiff_sol.exists_holomorphic isOpen_univ
  have hg_diff : Differentiable ℂ g := differentiableOn_univ.mp hg_diff_on
  rw [Measure.restrict_univ] at hg_ae
  let u_tilde : ℂ → ℂ := fun z ↦ h z - g z
  have hu_tilde_ae : u_tilde =ᵐ[volume] u := by
    filter_upwards [hg_ae] with z hz
    dsimp only [u_tilde]
    rw [← hz, Pi.sub_apply]; ring
  have hu_tilde_pt : ∀ z : ℂ,
      ‖u_tilde z‖ * Real.exp (-phiTrans μ (a j) z) ≤ 2 * C_A' * C_χ * ε := by
    intro z
    have heq : (fun w ↦ u_tilde w * (Real.exp (-phiTrans μ (a j) w) : ℂ)) =ᵐ[volume]
        fun w ↦ u w * (Real.exp (-phiTrans μ (a j) w) : ℂ) :=
      hu_tilde_ae.mono fun w hw ↦ by dsimp only; rw [hw]
    have hnorm_le : eLpNorm (fun w ↦ u_tilde w * (Real.exp (-phiTrans μ (a j) w) : ℂ)) ∞ volume ≤
        ENNReal.ofReal (2 * C_A' * C_χ * ε) := by
      rw [eLpNorm_congr_ae heq]
      calc eLpNorm (fun w ↦ u w * (Real.exp (-phiTrans μ (a j) w) : ℂ)) ∞ volume
          ≤ (C_A : ℝ≥0∞) *
              eLpNorm (fun w ↦ F w * (Real.exp (-phiTrans μ (a j) w) : ℂ)) ∞ volume := hu_norm
        _ ≤ ENNReal.ofReal C_A' * ENNReal.ofReal (2 * C_χ * ε) := by
            gcongr
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        _ = ENNReal.ofReal (2 * C_A' * C_χ * ε) := by
            rw [← ENNReal.ofReal_mul hCA_pos.le]; congr 1; ring
    have hc : Continuous fun w ↦ u_tilde w * (Real.exp (-phiTrans μ (a j) w) : ℂ) :=
      (hh_cd.continuous.sub hg_diff.continuous).mul (continuous_ofReal.comp hphi_j.neg.rexp)
    have hpt := pointwise_le_of_eLpNorm_infty_le hc (by positivity) hnorm_le z
    simpa only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hpt
  have hf_le1 : ∀ z, ‖f z‖ * Real.exp (-ψ z) ≤ 1 := fun z ↦ by
    have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-ψ z)) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one, ← hf_one]
      simp only [fockNorm, ↓reduceIte]
      exact le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-ψ w))) z
    rwa [ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
  have hg_mem : MemFock (phiTrans μ (a j)) ∞ g := by
    refine ⟨hg_diff, ?_⟩
    simp only [fockNorm, ↓reduceIte]
    refine (iSup_le (a := ENNReal.ofReal (4 / 3 + 2 * C_A' * C_χ * ε)) fun z ↦
      ENNReal.ofReal_le_ofReal ?_).trans_lt ENNReal.ofReal_lt_top
    have hh_le : ‖h z‖ * Real.exp (-phiTrans μ (a j) z) ≤ 4 / 3 := by
      by_cases hzR : R ≤ ‖z‖
      · dsimp only [h]
        rw [show χ z = 0 from hχ_zero z hzR]
        norm_num
      · have hzD'' : z ∈ D'' := by
          rw [mem_closedBall, dist_zero_right]; linarith [not_le.mp hzR]
        have hphi_le : Real.exp (-phiTrans μ (a j) z) ≤ (4 / 3) * Real.exp (-ψ z) := by
          rw [← hexp_η, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hj_phi z hzD'')).1])
        have hχ_le1 : |χ z| ≤ 1 := by rw [abs_of_nonneg (hχ_mem z).1]; exact (hχ_mem z).2
        calc ‖h z‖ * Real.exp (-phiTrans μ (a j) z)
            = |χ z| * (‖f z‖ * Real.exp (-phiTrans μ (a j) z)) := by
              simp [h, Real.norm_eq_abs, mul_assoc]
          _ ≤ 1 * (‖f z‖ * ((4 / 3) * Real.exp (-ψ z))) := by gcongr
          _ = 4 / 3 * (‖f z‖ * Real.exp (-ψ z)) := by ring
          _ ≤ 4 / 3 * 1 := by gcongr; exact hf_le1 z
          _ = 4 / 3 := mul_one _
    calc ‖g z‖ * Real.exp (-phiTrans μ (a j) z)
        = ‖h z - u_tilde z‖ * Real.exp (-phiTrans μ (a j) z) := by simp [u_tilde]
      _ ≤ (‖h z‖ + ‖u_tilde z‖) * Real.exp (-phiTrans μ (a j) z) := by
          gcongr; exact norm_sub_le _ _
      _ = ‖h z‖ * Real.exp (-phiTrans μ (a j) z) +
            ‖u_tilde z‖ * Real.exp (-phiTrans μ (a j) z) := add_mul _ _ _
      _ ≤ 4 / 3 + 2 * C_A' * C_χ * ε := add_le_add hh_le (hu_tilde_pt z)
  have hg_low : ENNReal.ofReal (1 / 2) ≤ fockNorm (phiTrans μ (a j)) ∞ g := by
    simp only [fockNorm, ↓reduceIte]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_iSup (fun w ↦ ENNReal.ofReal (‖g w‖ * Real.exp (-phiTrans μ (a j) w))) z₀)
    have hz₀D'' : z₀ ∈ D'' := by rw [mem_closedBall, dist_zero_right]; linarith
    have hphi_ge : (3 / 4 : ℝ) * Real.exp (-ψ z₀) ≤ Real.exp (-phiTrans μ (a j) z₀) := by
      rw [← hexp_neg_η, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hj_phi z₀ hz₀D'')).2])
    have hg_z₀ : g z₀ = f z₀ - u_tilde z₀ := by
      dsimp only [u_tilde, h]
      rw [show χ z₀ = 1 from hχ_one z₀ hz₀_ball.le]
      simp
    have hf_ge : 3 / 4 * (3 / 4) ≤ ‖f z₀‖ * Real.exp (-phiTrans μ (a j) z₀) := by
      calc (3 / 4 : ℝ) * (3 / 4) ≤ (3 / 4 : ℝ) * (‖f z₀‖ * Real.exp (-ψ z₀)) := by gcongr
        _ = ‖f z₀‖ * ((3 / 4 : ℝ) * Real.exp (-ψ z₀)) := by ring
        _ ≤ ‖f z₀‖ * Real.exp (-phiTrans μ (a j) z₀) := by gcongr
    have hu_z₀ : ‖u_tilde z₀‖ * Real.exp (-phiTrans μ (a j) z₀) ≤ 1 / 16 := by
      calc ‖u_tilde z₀‖ * Real.exp (-phiTrans μ (a j) z₀) ≤ 2 * C_A' * C_χ * ε := hu_tilde_pt z₀
        _ ≤ 1 / 16 := by linarith [hεA]
    have hnorm_sub : ‖f z₀‖ - ‖u_tilde z₀‖ ≤ ‖g z₀‖ := by
      rw [hg_z₀]
      exact norm_sub_norm_le _ _
    calc (1 / 2 : ℝ) ≤ 9 / 16 - 1 / 16 := by norm_num
      _ ≤ ‖f z₀‖ * Real.exp (-phiTrans μ (a j) z₀) -
            ‖u_tilde z₀‖ * Real.exp (-phiTrans μ (a j) z₀) := by linarith
      _ = (‖f z₀‖ - ‖u_tilde z₀‖) * Real.exp (-phiTrans μ (a j) z₀) := by ring
      _ ≤ ‖g z₀‖ * Real.exp (-phiTrans μ (a j) z₀) := by gcongr
  have hΓj_seq : seqNorm (phiTrans μ (a j)) ∞ ((· - a j) '' Γ) g ≤
      ENNReal.ofReal ((3 + 2 * C_A' * C_χ) * ε) := by
    simp only [seqNorm, ↓reduceIte]
    refine iSup₂_le fun γ hγΓ ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hγR : R ≤ ‖γ‖
    · have hgγ : g γ = -u_tilde γ := by
        dsimp only [u_tilde, h]
        rw [show χ γ = 0 from hχ_zero γ hγR]
        simp
      rw [hgγ, norm_neg]
      exact (hu_tilde_pt γ).trans (by
        have : 0 ≤ 3 * ε := by positivity
        linarith)
    · push Not at hγR
      have hγD'' : γ ∈ D'' := by rw [mem_closedBall, dist_zero_right]; linarith
      have hinf : infEDist γ ((Λ ∩ D'') ∪ frontier D'') < ENNReal.ofReal ρ :=
        (infEDist_le_frechetDist_of_mem (Or.inl ⟨hγΓ, hγD''⟩)).trans_lt hj_frechet
      obtain ⟨w, hw, hdw⟩ := (infEDist_lt_ofReal_iff hρ_pos).mp hinf
      rcases hw with ⟨hwΛ, hwD''⟩ | hwf
      · have hdist_lt : dist γ w < ρ₀ := hdw.trans_le (min_le_left _ _)
        have hosc := huc γ hγD'' w hwD'' hdist_lt
        have hw_le : ‖f w‖ * Real.exp (-ψ w) ≤ ε := by
          have h1 : ENNReal.ofReal (‖f w‖ * Real.exp (-ψ w)) ≤ ENNReal.ofReal ε := by
            refine le_trans ?_ hlt.le
            simp only [seqNorm, ↓reduceIte]
            exact le_iSup₂ (f := fun l _ ↦ ENNReal.ofReal (‖f l‖ * Real.exp (-ψ l))) w hwΛ
          rwa [ENNReal.ofReal_le_ofReal_iff hε.le] at h1
        have hfγ_le : ‖f γ‖ * Real.exp (-ψ γ) ≤ 2 * ε := by
          have h1 : ‖f γ‖ * Real.exp (-ψ γ) - ‖f w‖ * Real.exp (-ψ w) ≤ ε :=
            (abs_lt.mp hosc).2.le
          linarith
        have hphi_le : Real.exp (-phiTrans μ (a j) γ) ≤ (4 / 3) * Real.exp (-ψ γ) := by
          rw [← hexp_η, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hj_phi γ hγD'')).1])
        have hχ_le1 : |χ γ| ≤ 1 := by rw [abs_of_nonneg (hχ_mem γ).1]; exact (hχ_mem γ).2
        have hhγ : ‖h γ‖ * Real.exp (-phiTrans μ (a j) γ) ≤ 3 * ε := by
          calc ‖h γ‖ * Real.exp (-phiTrans μ (a j) γ)
              = |χ γ| * (‖f γ‖ * Real.exp (-phiTrans μ (a j) γ)) := by
                simp [h, Real.norm_eq_abs, mul_assoc]
            _ ≤ 1 * (‖f γ‖ * ((4 / 3) * Real.exp (-ψ γ))) := by gcongr
            _ = (4 / 3) * (‖f γ‖ * Real.exp (-ψ γ)) := by ring
            _ ≤ (4 / 3) * (2 * ε) := by gcongr
            _ ≤ 3 * ε := by linarith
        calc ‖g γ‖ * Real.exp (-phiTrans μ (a j) γ)
            = ‖h γ - u_tilde γ‖ * Real.exp (-phiTrans μ (a j) γ) := by simp [u_tilde]
          _ ≤ (‖h γ‖ + ‖u_tilde γ‖) * Real.exp (-phiTrans μ (a j) γ) := by
              gcongr; exact norm_sub_le _ _
          _ = ‖h γ‖ * Real.exp (-phiTrans μ (a j) γ) +
                ‖u_tilde γ‖ * Real.exp (-phiTrans μ (a j) γ) := add_mul _ _ _
          _ ≤ 3 * ε + 2 * C_A' * C_χ * ε := add_le_add hhγ (hu_tilde_pt γ)
          _ = (3 + 2 * C_A' * C_χ) * ε := by ring
      · exfalso
        rw [frontier_closedBall' 0 (R + 1), mem_sphere_iff_norm, sub_zero] at hwf
        have htri : R + 1 ≤ ‖γ‖ + dist γ w := by
          rw [← hwf]; simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' w γ
        linarith [min_le_right ρ₀ (1 / 2)]
  have hcontra : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) := by
    calc ENNReal.ofReal (1 / 2) ≤ fockNorm (phiTrans μ (a j)) ∞ g := hg_low
      _ ≤ C₀ * seqNorm (phiTrans μ (a j)) ∞ ((· - a j) '' Γ) g := hC₀ j g hg_mem
      _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) * ENNReal.ofReal ((3 + 2 * C_A' * C_χ) * ε) := by
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (((C₀ : ℝ) + 1) * (3 + 2 * C_A' * C_χ) * ε) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hεC
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcontra
  linarith


end BD
