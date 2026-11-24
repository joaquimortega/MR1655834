import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits


/-!
# M11 auxiliary lemmas for Lemma 8

Helpers for `BD.lemma8` (p. 264): normalization of a failing sampling inequality for `p = ∞`,
uniform convergence of `‖g_j‖ e^{-ψ_j}`, vanishing of a locally uniform limit on the compactwise
limit set, and the exact Fock-shift weight identity (NOTEBOOK N-22).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

lemma ennreal_mul_iSup' {ι : Sort*} {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (f : ι → ℝ≥0∞) : a * ⨆ i, f i = ⨆ i, a * f i := by
  refine le_antisymm ?_ (iSup_le fun i ↦ by gcongr; exact le_iSup f i)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl hat)]
  refine iSup_le fun i ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl hat), mul_comm]
  exact le_iSup (fun j ↦ a * f j) i

/-- If `Γ` is not sampling for `𝓕^∞_φ`, then for each `j` there is a normalized `f ∈ 𝓕^∞_φ`
with `‖f‖ = 1` and `|f| e^{-φ} ≤ 1/(j+1)` on `Γ`. -/
lemma exists_normalized_of_not_isSampling_top {φ : ℂ → ℝ} {Γ : Set ℂ}
    (hnotS : ¬ IsSampling φ ∞ Γ) (j : ℕ) :
    ∃ f : ℂ → ℂ, MemFock φ ∞ f ∧ fockNorm φ ∞ f = 1 ∧
      ∀ γ ∈ Γ, ‖f γ‖ * Real.exp (-φ γ) ≤ 1 / (j + 1 : ℝ) := by
  simp only [IsSampling, not_exists, not_and, not_forall, not_le] at hnotS
  obtain ⟨f, hf, hbad⟩ := hnotS ((j : ℝ≥0) + 1) (by positivity)
  have hbad' : (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ f < fockNorm φ ∞ f :=
    hbad (fun h ↦ (h rfl).elim)
  have hf_pos : 0 < fockNorm φ ∞ f := lt_of_le_of_lt zero_le hbad'
  have hf_ne_top : fockNorm φ ∞ f ≠ ∞ := hf.2.ne
  set α : ℝ := (fockNorm φ ∞ f).toReal
  have hα : 0 < α := ENNReal.toReal_pos hf_pos.ne' hf_ne_top
  let F : ℂ → ℂ := fun z ↦ ((α⁻¹ : ℝ) : ℂ) * f z
  have hF_one : fockNorm φ ∞ F = 1 := by
    simp only [fockNorm, ↓reduceIte, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hα), mul_assoc, ENNReal.ofReal_mul (inv_pos.mpr hα).le]
    rw [← ennreal_mul_iSup' (ENNReal.ofReal_pos.mpr (inv_pos.mpr hα)).ne' ENNReal.ofReal_ne_top,
      show (⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) = fockNorm φ ∞ f from rfl,
      ← ENNReal.ofReal_toReal hf_ne_top, ← ENNReal.ofReal_mul (inv_pos.mpr hα).le,
      inv_mul_cancel₀ hα.ne', ENNReal.ofReal_one]
  refine ⟨F, ⟨hf.1.const_mul _, by rw [hF_one]; exact ENNReal.one_lt_top⟩,
    hF_one, fun γ hγ ↦ ?_⟩
  have hseq_lt : (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ F < 1 := by
    have hseq_eq : seqNorm φ ∞ Γ F = ENNReal.ofReal α⁻¹ * seqNorm φ ∞ Γ f := by
      simp only [seqNorm, ↓reduceIte, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hα), mul_assoc, ENNReal.ofReal_mul (inv_pos.mpr hα).le]
      simp_rw [← ennreal_mul_iSup' (ENNReal.ofReal_pos.mpr (inv_pos.mpr hα)).ne'
        ENNReal.ofReal_ne_top]
    rw [hseq_eq, mul_left_comm]
    calc ENNReal.ofReal α⁻¹ * ((((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ f)
        < ENNReal.ofReal α⁻¹ * ENNReal.ofReal α := by
          rw [ENNReal.ofReal_toReal hf_ne_top]
          exact (ENNReal.mul_lt_mul_iff_right
            (ENNReal.ofReal_pos.mpr (inv_pos.mpr hα)).ne'
            ENNReal.ofReal_ne_top).mpr hbad'
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hα).le, inv_mul_cancel₀ hα.ne',
            ENNReal.ofReal_one]
  have hγ_le : ENNReal.ofReal ((j + 1 : ℝ) * (‖F γ‖ * Real.exp (-φ γ))) ≤ 1 := by
    have h1 : ENNReal.ofReal (‖F γ‖ * Real.exp (-φ γ)) ≤ seqNorm φ ∞ Γ F := by
      simp only [seqNorm, ↓reduceIte]
      exact le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal (‖F x‖ * Real.exp (-φ x))) γ hγ
    calc ENNReal.ofReal ((j + 1 : ℝ) * (‖F γ‖ * Real.exp (-φ γ)))
        = (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (‖F γ‖ * Real.exp (-φ γ)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
          push_cast; rfl
      _ ≤ (((j : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Γ F := by gcongr
      _ ≤ 1 := hseq_lt.le
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hγ_le
  rwa [le_div_iff₀ (by positivity : (0 : ℝ) < j + 1), mul_comm]

/-- A function of norm `1` in `𝓕^∞_φ` has a point where `|f| e^{-φ} > 1/2`. -/
lemma exists_point_of_fockNorm_one {φ : ℂ → ℝ} {f : ℂ → ℂ} (h : fockNorm φ ∞ f = 1) :
    ∃ a : ℂ, 1 / 2 < ‖f a‖ * Real.exp (-φ a) := by
  have h12_lt : ENNReal.ofReal (1 / 2) < fockNorm φ ∞ f := by
    rw [h, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
  simp only [fockNorm, ↓reduceIte] at h12_lt
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp h12_lt
  refine ⟨a, ?_⟩
  by_contra hle; push Not at hle
  exact ha.not_ge (ENNReal.ofReal_le_ofReal hle)

/-- Uniform convergence of `‖g_j‖ e^{-ψ_j}` on a compact set. -/
lemma tendstoUniformlyOn_norm_mul_exp_neg {gs : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {ps : ℕ → ℂ → ℝ}
    {ψ : ℂ → ℝ} (hg : Differentiable ℂ g) (hψ : Continuous ψ)
    (hg_loc : TendstoLocallyUniformly gs g atTop) (hp_loc : TendstoLocallyUniformly ps ψ atTop)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j w ↦ ‖gs j w‖ * Real.exp (-ps j w))
      (fun w ↦ ‖g w‖ * Real.exp (-ψ w)) atTop K := by
  have hg_unif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hg_loc) K hK
  have hp_unif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hp_loc) K hK
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hBg' : ∀ w ∈ K, ‖g w‖ ≤ max Bg 0 := fun w hw ↦
    (hBg w hw).trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hg_unif hp_unif ⊢
  intro δ hδ
  set C_exp := Real.exp (Bψ + 1)
  set δ₁ := min 1 (δ / (2 * C_exp))
  set δ₂ := min 1 (δ / (2 * (max Bg 0 + 1) * C_exp))
  have hδ₁ : 0 < δ₁ := lt_min one_pos (by positivity)
  have hδ₂ : 0 < δ₂ := lt_min one_pos (by positivity)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hg_unif δ₁ hδ₁)
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hp_unif δ₂ hδ₂)
  refine eventually_atTop.mpr ⟨max J₁ J₂, fun j hj w hw ↦ ?_⟩
  have hgw := hJ₁ j ((le_max_left J₁ J₂).trans hj) w hw
  have hφw := hJ₂ j ((le_max_right J₁ J₂).trans hj) w hw
  have hφ_diff : |ps j w - ψ w| < δ₂ := by
    simpa only [Real.dist_eq, abs_sub_comm] using hφw
  have hφ_bd : Real.exp (-ps j w) ≤ C_exp := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -ψ w ≤ Bψ := by linarith [(abs_le.mp (hBψ w hw)).1]
    have h2 : |ps j w - ψ w| ≤ 1 := hφ_diff.le.trans (min_le_left _ _)
    linarith [(abs_le.mp h2).1]
  have hexp_diff : |Real.exp (-ps j w) - Real.exp (-ψ w)| ≤
      C_exp * |ps j w - ψ w| := by
    set x := -ps j w
    set y := -ψ w
    have hx_le : x ≤ Bψ + 1 := by
      have h1 : -ψ w ≤ Bψ := by linarith [(abs_le.mp (hBψ w hw)).1]
      have h2 : |ps j w - ψ w| ≤ 1 := hφ_diff.le.trans (min_le_left _ _)
      linarith [(abs_le.mp h2).1]
    have hy_le : y ≤ Bψ + 1 := by
      have h1 : -ψ w ≤ Bψ := by linarith [(abs_le.mp (hBψ w hw)).1]
      linarith
    have hmv : ∀ a b : ℝ, a ≤ b → b ≤ Bψ + 1 →
        Real.exp b - Real.exp a ≤ C_exp * (b - a) := by
      intro a b hab hb
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.exp hlt
          Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
        rw [Real.deriv_exp, eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
        rw [← hslope]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (hc.2.le.trans hb)) (sub_nonneg.mpr hab)
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)), neg_sub,
        show |ps j w - ψ w| = y - x by
          rw [abs_of_nonneg (by dsimp [x, y] at hxy; linarith)]; dsimp [x, y]; ring]
      exact hmv x y hxy hy_le
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
        show |ps j w - ψ w| = x - y by
          rw [abs_of_nonpos (by dsimp [x, y] at hyx; linarith)]; dsimp [x, y]; ring]
      exact hmv y x hyx hx_le
  rw [Real.dist_eq, abs_sub_comm]
  have htri : |‖gs j w‖ * Real.exp (-ps j w) -
        ‖g w‖ * Real.exp (-ψ w)| ≤
      |‖gs j w‖ - ‖g w‖| * Real.exp (-ps j w) +
        ‖g w‖ * |Real.exp (-ps j w) - Real.exp (-ψ w)| := by
    have heq : ‖gs j w‖ * Real.exp (-ps j w) -
          ‖g w‖ * Real.exp (-ψ w) =
        (‖gs j w‖ - ‖g w‖) * Real.exp (-ps j w) +
          ‖g w‖ * (Real.exp (-ps j w) - Real.exp (-ψ w)) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (norm_nonneg _)]
  have hnorm_diff : |‖gs j w‖ - ‖g w‖| < δ₁ := by
    have h1 : dist (gs j w) (g w) < δ₁ := by
      rw [dist_comm]
      exact hgw
    rw [dist_eq_norm] at h1
    exact (abs_norm_sub_norm_le _ _).trans_lt h1
  have hterm1 : |‖gs j w‖ - ‖g w‖| * Real.exp (-ps j w) < δ / 2 := by
    calc |‖gs j w‖ - ‖g w‖| * Real.exp (-ps j w)
        ≤ |‖gs j w‖ - ‖g w‖| * C_exp :=
          mul_le_mul_of_nonneg_left hφ_bd (abs_nonneg _)
      _ < δ₁ * C_exp := mul_lt_mul_of_pos_right hnorm_diff (Real.exp_pos _)
      _ ≤ (δ / (2 * C_exp)) * C_exp := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by
          have hCexp_ne : C_exp ≠ 0 := (Real.exp_pos _).ne'
          field_simp
  have hterm2 : ‖g w‖ * |Real.exp (-ps j w) - Real.exp (-ψ w)| < δ / 2 := by
    calc ‖g w‖ * |Real.exp (-ps j w) - Real.exp (-ψ w)|
        ≤ ‖g w‖ * (C_exp * |ps j w - ψ w|) :=
          mul_le_mul_of_nonneg_left hexp_diff (norm_nonneg _)
      _ ≤ (max Bg 0 + 1) * (C_exp * |ps j w - ψ w|) := by
          gcongr; linarith [hBg' w hw]
      _ < (max Bg 0 + 1) * (C_exp * δ₂) := by
          have : 0 < max Bg 0 + 1 := by positivity
          have : 0 < C_exp := Real.exp_pos _
          gcongr
      _ ≤ (max Bg 0 + 1) * (C_exp * (δ / (2 * (max Bg 0 + 1) * C_exp))) := by
          gcongr; exact min_le_right _ _
      _ = δ / 2 := by
          have hne1 : max Bg 0 + 1 ≠ 0 := by positivity
          have hne2 : C_exp ≠ 0 := (Real.exp_pos _).ne'
          field_simp
  linarith

/-- A locally uniform limit `g` of `g_j`, with `|g_j| e^{-ψ_j} ≤ δ_j → 0` on sets `Q_j ⇀ Λ`,
satisfies `g = 0` on `Λ`. -/
lemma vanish_of_tendstoCompactwise_limit {Qs : ℕ → Set ℂ} {Λ : Set ℂ} (hΛ : IsClosed Λ)
    (hconv : TendstoCompactwise Qs Λ) {gs : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {ps : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ}
    (hg : Differentiable ℂ g) (hψ : Continuous ψ)
    (hg_loc : TendstoLocallyUniformly gs g atTop) (hp_loc : TendstoLocallyUniformly ps ψ atTop)
    {δs : ℕ → ℝ} (hδ : Tendsto δs atTop (𝓝 0))
    (hbd : ∀ j, ∀ w ∈ Qs j, ‖gs j w‖ * Real.exp (-ps j w) ≤ δs j) :
    ∀ l ∈ Λ, g l = 0 := by
  intro l hl
  suffices hzero : ‖g l‖ * Real.exp (-ψ l) = 0 from
    norm_eq_zero.mp (mul_eq_zero.mp hzero |>.resolve_right (Real.exp_pos _).ne')
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (by positivity)
  rw [zero_add]
  have hK : IsCompact (closedBall l 1) := isCompact_closedBall l 1
  have h_unif_w := tendstoUniformlyOn_norm_mul_exp_neg hg hψ hg_loc hp_loc hK
  have hF1 := ((tendstoCompactwise_iff_fell hΛ).mp hconv).1 l hl
  have h_unif_ev : ∀ᶠ j in atTop, ∀ w ∈ closedBall l 1,
      |‖g w‖ * Real.exp (-ψ w) - ‖gs j w‖ * Real.exp (-ps j w)| < ε / 3 :=
    Metric.tendstoUniformlyOn_iff.mp h_unif_w (ε / 3) (by positivity)
  have h_cont_gψ : ContinuousAt (fun w : ℂ ↦ ‖g w‖ * Real.exp (-ψ w)) l :=
    (hg.continuous.norm.mul hψ.neg.rexp).continuousAt
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp h_cont_gψ (ε / 3) (by positivity)
  have hw_r_ev : ∀ᶠ j in atTop, ∃ w ∈ Qs j, dist l w < min r 1 :=
    hF1 (min r 1) (lt_min hr one_pos)
  have hδ_ev : ∀ᶠ j in atTop, δs j < ε / 3 := hδ.eventually (gt_mem_nhds (by positivity))
  obtain ⟨j, ⟨w, hw_mem, hw_dist⟩, hj_unif, hj_δ⟩ := (hw_r_ev.and (h_unif_ev.and hδ_ev)).exists
  have hwK : w ∈ closedBall l 1 := mem_closedBall.mpr
    (by rw [dist_comm]; exact (hw_dist.trans_le (min_le_right _ _)).le)
  have h1 : ‖gs j w‖ * Real.exp (-ps j w) < ε / 3 := (hbd j w hw_mem).trans_lt hj_δ
  have h2 := hj_unif w hwK
  have h3 : |‖g l‖ * Real.exp (-ψ l) - ‖g w‖ * Real.exp (-ψ w)| < ε / 3 := by
    have hd := hr_lt (by rw [dist_comm]; exact hw_dist.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, abs_sub_comm] at hd
  linarith [(abs_lt.mp h2).2, (abs_lt.mp h3).2]

/-- Adding `ε_j |z|²` with `ε_j → 0` preserves locally uniform convergence. -/
lemma tendstoLocallyUniformly_add_eps_sq {ps : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ} {ε : ℕ → ℝ}
    (hp : TendstoLocallyUniformly ps ψ atTop) (hε : Tendsto ε atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun j z ↦ ps j z + ε j * ‖z‖ ^ 2) ψ atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hp ⊢
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hp := hp K hK
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
  intro δ hδ
  have hpos : 0 < δ / 2 / (R ^ 2 + 1) := by positivity
  filter_upwards [hp (δ / 2) (by positivity), (Metric.tendsto_nhds.mp hε) _ hpos] with j hj hεj z hz
  have hz2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR z hz) 2
  have h1 := hj z hz
  rw [Real.dist_eq] at h1 hεj ⊢
  rw [sub_zero] at hεj
  have h2 : |ε j * ‖z‖ ^ 2| < δ / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2)]
    calc |ε j| * ‖z‖ ^ 2 ≤ |ε j| * (R ^ 2 + 1) := by gcongr; linarith
      _ < δ / 2 / (R ^ 2 + 1) * (R ^ 2 + 1) := by gcongr
      _ = δ / 2 := by field_simp
  have : ψ z - (ps j z + ε j * ‖z‖ ^ 2) = (ψ z - ps j z) - ε j * ‖z‖ ^ 2 := by ring
  rw [this]
  calc _ ≤ |ψ z - ps j z| + |ε j * ‖z‖ ^ 2| := abs_sub _ _
    _ < δ := by linarith
/-- Pointwise bound `|f| e^{-φ} ≤ 1` from `‖f‖_{φ,∞} = 1`. -/
lemma norm_mul_exp_le_one_of_fockNorm_one {φ : ℂ → ℝ} {f : ℂ → ℂ} (h : fockNorm φ ∞ f = 1)
    (z : ℂ) : ‖f z‖ * Real.exp (-φ z) ≤ 1 := by
  have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ 1 := by
    rw [← h]
    simp only [fockNorm, ↓reduceIte]
    exact le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) z
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1

/-- Locally uniform convergence passes to strictly monotone subsequences. -/
lemma tendstoLocallyUniformly_comp_strictMono {F : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (h : TendstoLocallyUniformly F f atTop) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoLocallyUniformly (fun j ↦ F (σ j)) f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (h K hK) ε hε)

/-- The entire correction factor `exp(-ε (2 ζ̄ z + |ζ|²))` of NOTEBOOK N-22. -/
def fockShift (ε : ℝ) (ζ : ℂ) (z : ℂ) : ℂ :=
  (ε : ℂ) * (2 * (starRingEnd ℂ ζ) * z + ((‖ζ‖ ^ 2 : ℝ) : ℂ))

lemma differentiable_fockShift (ε : ℝ) (ζ : ℂ) : Differentiable ℂ (fockShift ε ζ) := by
  unfold fockShift; fun_prop

/-- Exact pointwise weight identity (8.3) for the translated function with Fock shift factor. -/
lemma shifted_weight_identity {φ : ℂ → ℝ} {μ : Measure ℂ} (ζ : ℂ) (ε : ℝ) {q : ℂ → ℂ}
    (hq : ∀ z, (q z).re = phiTrans μ ζ z - φ (z + ζ)) (f : ℂ → ℂ) (z : ℂ) :
    ‖Complex.exp (q z - fockShift ε ζ z) * f (z + ζ)‖ * Real.exp (-(phiTrans μ ζ z + ε * ‖z‖ ^ 2))
      = ‖f (z + ζ)‖ * Real.exp (-(φ (z + ζ) + ε * ‖z + ζ‖ ^ 2)) := by
  have hre : (fockShift ε ζ z).re = ε * (2 * (z * starRingEnd ℂ ζ).re + ‖ζ‖ ^ 2) := by
    simp only [fockShift, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hn : ‖z + ζ‖ ^ 2 = ‖z‖ ^ 2 + ‖ζ‖ ^ 2 + 2 * (z * starRingEnd ℂ ζ).re := by
    simp only [Complex.sq_norm, Complex.normSq_add]
  rw [norm_mul, Complex.norm_exp, Complex.sub_re, hq z, hre, hn]
  rw [mul_right_comm _ ‖f (z + ζ)‖, ← Real.exp_add, mul_comm _ ‖f (z + ζ)‖]
  congr 1
  rw [Real.exp_eq_exp]
  ring

end BD
