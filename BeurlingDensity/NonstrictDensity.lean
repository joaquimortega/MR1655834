import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits
import BeurlingDensity.Comparison
import BerndtssonOrtegaCerda.Plane.Averaged

/-!
# M08 — Nonstrict density conditions (Corollary 1, Proposition 4, Corollary 2)

Strip/rectangle construction of uniformly separated test sequences with prescribed uniform density
`1 / c`, bridge to `BOC.theorem2a` and `BOC.theorem2b` via smooth regularization, **Corollary 1**
(p. 258, with the citation/density swaps corrected, NOTEBOOK N-16), **Proposition 4** (pp. 258–259,
with explicit `IsFiniteUnionSeparated Γ`, NOTEBOOK N-17), and **Corollary 2** (p. 259).

See `blueprint/M08_NonstrictDensity.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Section 1: Strip/rectangle construction of test sequences -/

private def stripRect (k : ℤ) (a b : ℝ) : Set ℂ :=
  {w : ℂ | (k : ℝ) ≤ w.re ∧ w.re < (k : ℝ) + 1 ∧ a ≤ w.im ∧ w.im < b}

private lemma measurableSet_stripRect (k : ℤ) (a b : ℝ) : MeasurableSet (stripRect k a b) := by
  have heq : stripRect k a b =
      (Complex.reCLM ⁻¹' Ico (k : ℝ) ((k : ℝ) + 1)) ∩
      (Complex.imCLM ⁻¹' Ico a b) := by
    ext u; simp [stripRect, mem_Ico, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable)

private lemma volume_stripRect (k : ℤ) (a b : ℝ) :
    volume (stripRect k a b) = ENNReal.ofReal (b - a) := by
  have heq : stripRect k a b =
      Complex.measurableEquivRealProd ⁻¹' (Ico (k : ℝ) ((k : ℝ) + 1) ×ˢ Ico a b) := by
    ext u; simp [stripRect, mem_prod, mem_Ico, and_assoc]
  rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp only [add_sub_cancel_left, ENNReal.ofReal_one, one_mul]

private lemma mu_stripRect_ne_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (k : ℤ) (a b : ℝ) :
    μ (stripRect k a b) ≠ ⊤ := by
  have hle : μ (stripRect k a b) ≤ ENNReal.ofReal M * volume (stripRect k a b) :=
    hφ.measure_le _ (measurableSet_stripRect k a b)
  rcases le_or_gt a b with _ | hba
  · rw [volume_stripRect k a b] at hle
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  · have hemp : stripRect k a b = ∅ := by
      ext u; simp only [stripRect, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _ _ h1; exact (hba.trans_le h1).le
    rw [hemp, measure_empty]; exact ENNReal.zero_ne_top

private lemma stripRect_union {k : ℤ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    stripRect k a c = stripRect k a b ∪ stripRect k b c := by
  ext u
  simp only [stripRect, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_ge u.im b with hub | hbu
    · exact Or.inl ⟨h1, h2, h3, hub⟩
    · exact Or.inr ⟨h1, h2, hbu, h4⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2, h3, h4.trans_le hbc⟩
    · exact ⟨h1, h2, hab.trans h3, h4⟩

private lemma stripRect_disjoint_im {k : ℤ} (a b c : ℝ) :
    Disjoint (stripRect k a b) (stripRect k b c) :=
  Set.disjoint_left.mpr fun _ ⟨_, _, _, h1⟩ ⟨_, _, h2, _⟩ ↦ (h1.trans_le h2).false

private noncomputable def stripMass (μ : Measure ℂ) (k : ℤ) (y : ℝ) : ℝ :=
  if 0 ≤ y then (μ (stripRect k 0 y)).toReal else -(μ (stripRect k y 0)).toReal

private lemma stripMass_sub {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (k : ℤ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    stripMass μ k y₂ - stripMass μ k y₁ = (μ (stripRect k y₁ y₂)).toReal := by
  have hmeas_add : ∀ a b c : ℝ, a ≤ b → b ≤ c →
      (μ (stripRect k a c)).toReal = (μ (stripRect k a b)).toReal +
        (μ (stripRect k b c)).toReal := fun a b c hab hbc ↦ by
    rw [stripRect_union hab hbc, measure_union (stripRect_disjoint_im a b c)
      (measurableSet_stripRect k b c), ENNReal.toReal_add (mu_stripRect_ne_top hφ k a b)
      (mu_stripRect_ne_top hφ k b c)]
  rcases le_or_gt 0 y₁ with h1 | h1
  · have h2 : 0 ≤ y₂ := h1.trans hy
    simp only [stripMass, h1, h2, ↓reduceIte]
    linarith [hmeas_add 0 y₁ y₂ h1 hy]
  · rcases le_or_gt 0 y₂ with h2 | h2
    · simp only [stripMass, h1.not_ge, h2, ↓reduceIte, sub_neg_eq_add]
      rw [hmeas_add y₁ 0 y₂ h1.le h2, add_comm]
    · simp only [stripMass, h1.not_ge, h2.not_ge, ↓reduceIte]
      linarith [hmeas_add y₁ y₂ 0 hy h2.le]

private lemma stripMass_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (k : ℤ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    m * (y₂ - y₁) ≤ stripMass μ k y₂ - stripMass μ k y₁ ∧
      stripMass μ k y₂ - stripMass μ k y₁ ≤ M * (y₂ - y₁) := by
  rw [stripMass_sub hφ k hy]
  have hge := hφ.measure_ge (stripRect k y₁ y₂) (measurableSet_stripRect k y₁ y₂)
  have hle := hφ.measure_le (stripRect k y₁ y₂) (measurableSet_stripRect k y₁ y₂)
  rw [volume_stripRect k y₁ y₂] at hge hle
  rw [← ENNReal.ofReal_mul hφ.hm.le] at hge
  rw [← ENNReal.ofReal_mul (hφ.hm.le.trans hφ.hmM)] at hle
  have hfin := mu_stripRect_ne_top hφ k y₁ y₂
  rw [← ENNReal.ofReal_toReal hfin] at hge hle
  exact ⟨(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hge,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hφ.hm.le.trans hφ.hmM) (sub_nonneg.2 hy))).1 hle⟩

private lemma stripMass_bijective {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (k : ℤ) :
    Function.Bijective (stripMass μ k) ∧ StrictMono (stripMass μ k) := by
  have hmono : StrictMono (stripMass μ k) := fun a b hab ↦ by
    have h1 := (stripMass_bounds hφ k hab.le).1
    have h2 : 0 < m * (b - a) := mul_pos hφ.hm (sub_pos.2 hab)
    linarith
  have hcont : Continuous (stripMass μ k) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hM : 0 < M := hφ.hm.trans_le hφ.hmM
    refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · have hbd := (stripMass_bounds hφ k hxy).2
      have hnn : 0 ≤ stripMass μ k y - stripMass μ k x := by
        linarith [(stripMass_bounds hφ k hxy).1, mul_nonneg hφ.hm.le (sub_nonneg.2 hxy)]
      rw [abs_of_nonneg hnn]
      have hxy' : y - x < ε / M := (abs_lt.1 hy).2
      calc stripMass μ k y - stripMass μ k x ≤ M * (y - x) := hbd
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hxy' hM
        _ = ε := mul_div_cancel₀ _ hM.ne'
    · have hbd := (stripMass_bounds hφ k hyx).2
      have hnn : 0 ≤ stripMass μ k x - stripMass μ k y := by
        linarith [(stripMass_bounds hφ k hyx).1, mul_nonneg hφ.hm.le (sub_nonneg.2 hyx)]
      rw [abs_sub_comm, abs_of_nonneg hnn]
      have hyx' : x - y < ε / M := by linarith [(abs_lt.1 hy).1]
      calc stripMass μ k x - stripMass μ k y ≤ M * (x - y) := hbd
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hyx' hM
        _ = ε := mul_div_cancel₀ _ hM.ne'
  have h0 : stripMass μ k 0 = 0 := by
    have hemp : stripRect k 0 0 = ∅ := by
      ext u; simp only [stripRect, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _ _ h1; exact h1
    simp [stripMass, hemp]
  refine ⟨⟨hmono.injective, fun t ↦ ?_⟩, hmono⟩
  set R : ℝ := |t| / m + 1
  have hR : 0 < R := by have := hφ.hm; positivity
  have hlo : stripMass μ k (-R) ≤ t := by
    have h1 := (stripMass_bounds hφ k (by linarith : -R ≤ 0)).1
    rw [h0, zero_sub] at h1
    have ht1 : -|t| ≤ t := neg_abs_le t
    have hmR : m * R = |t| + m := by simp only [R]; field_simp [hφ.hm.ne']
    linarith [hφ.hm]
  have hhi : t ≤ stripMass μ k R := by
    have h1 := (stripMass_bounds hφ k hR.le).1
    rw [h0, sub_zero] at h1
    have ht1 : t ≤ |t| := le_abs_self t
    have hmR : m * R = |t| + m := by simp only [R]; field_simp [hφ.hm.ne']
    linarith [hφ.hm]
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨y, hy⟩

private lemma mu_ball_pos_ne_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    0 < μ (ball z R) ∧ μ (ball z R) ≠ ⊤ := by
  have h1 := hφ.measure_ge (ball z R) measurableSet_ball
  have h2 := hφ.measure_le (ball z R) measurableSet_ball
  rw [BOC.volume_ball_complex z hR.le] at h1 h2
  exact ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.2 hφ.hm).ne'
    (ENNReal.ofReal_pos.2 (by positivity)).ne').trans_le h1,
    (h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne⟩

private lemma mu_ball_add_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) :
    μ (ball z (R + D)) ≤
      ENNReal.ofReal (1 + (M / m) * (2 * D / R + D ^ 2 / R ^ 2)) * μ (ball z R) := by
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  have hsub : ball z R ⊆ ball z (R + D) := ball_subset_ball (by linarith)
  have hlow : ENNReal.ofReal (m * Real.pi * R ^ 2) ≤ μ (ball z R) := by
    have h1 := hφ.measure_ge (ball z R) measurableSet_ball
    rw [BOC.volume_ball_complex z hR.le, ← ENNReal.ofReal_mul hφ.hm.le] at h1
    simpa only [mul_assoc] using h1
  have hdiff_le : μ (ball z (R + D) \ ball z R) ≤
      ENNReal.ofReal (M * Real.pi * (2 * R * D + D ^ 2)) := by
    have hvol : volume (ball z (R + D) \ ball z R) =
        ENNReal.ofReal (Real.pi * (2 * R * D + D ^ 2)) := by
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        BOC.volume_ball_complex z (by linarith), BOC.volume_ball_complex z hR.le,
        ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (sq_nonneg R))]
      congr 1; ring
    have h1 := hφ.measure_le (ball z (R + D) \ ball z R)
      (measurableSet_ball.diff measurableSet_ball)
    rw [hvol, ← ENNReal.ofReal_mul hM.le] at h1
    simpa only [mul_assoc] using h1
  have hratio : μ (ball z (R + D) \ ball z R) ≤
      ENNReal.ofReal ((M / m) * (2 * D / R + D ^ 2 / R ^ 2)) * μ (ball z R) := by
    calc μ (ball z (R + D) \ ball z R)
        ≤ ENNReal.ofReal (M * Real.pi * (2 * R * D + D ^ 2)) := hdiff_le
      _ = ENNReal.ofReal ((M / m) * (2 * D / R + D ^ 2 / R ^ 2)) *
            ENNReal.ofReal (m * Real.pi * R ^ 2) := by
          rw [← ENNReal.ofReal_mul (by have := hφ.hm; positivity)]
          congr 1; field_simp [hφ.hm.ne', hR.ne']
      _ ≤ ENNReal.ofReal ((M / m) * (2 * D / R + D ^ 2 / R ^ 2)) * μ (ball z R) := by gcongr
  have hsplit : μ (ball z (R + D)) = μ (ball z R) + μ (ball z (R + D) \ ball z R) := by
    rw [← measure_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball),
      Set.union_sdiff_cancel hsub]
  rw [hsplit, ENNReal.ofReal_add zero_le_one (by have := hφ.hm; positivity), ENNReal.ofReal_one,
    add_mul, one_mul]
  exact add_le_add_right hratio _

private lemma mu_ball_sub_ge {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R D : ℝ} (hD : 0 ≤ D) (hRD : D < R)
    (hR_big : 2 * M * D / m < R) :
    ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) ≤ μ (ball z (R - D)) := by
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  have hR : 0 < R := hD.trans_lt hRD
  have hsub : ball z (R - D) ⊆ ball z R := ball_subset_ball (by linarith)
  have hdiff_le : μ (ball z R \ ball z (R - D)) ≤ ENNReal.ofReal (2 * M * Real.pi * R * D) := by
    have hvol : volume (ball z R \ ball z (R - D)) =
        ENNReal.ofReal (Real.pi * (2 * R * D - D ^ 2)) := by
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        BOC.volume_ball_complex z hR.le, BOC.volume_ball_complex z (by linarith),
        ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (sq_nonneg (R - D)))]
      congr 1; ring
    have h1 := hφ.measure_le (ball z R \ ball z (R - D))
      (measurableSet_ball.diff measurableSet_ball)
    rw [hvol, ← ENNReal.ofReal_mul hM.le] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [mul_nonneg (mul_nonneg hM.le Real.pi_pos.le) (sq_nonneg D),
      show M * (Real.pi * (2 * R * D - D ^ 2)) =
        2 * M * Real.pi * R * D - M * Real.pi * D ^ 2 by ring]
  have hlow : ENNReal.ofReal (m * Real.pi * R ^ 2) ≤ μ (ball z R) := by
    have h1 := hφ.measure_ge (ball z R) measurableSet_ball
    rw [BOC.volume_ball_complex z hR.le, ← ENNReal.ofReal_mul hφ.hm.le] at h1
    simpa only [mul_assoc] using h1
  have hratio : μ (ball z R \ ball z (R - D)) ≤
      ENNReal.ofReal (2 * M * D / (m * R)) * μ (ball z R) := by
    calc μ (ball z R \ ball z (R - D))
        ≤ ENNReal.ofReal (2 * M * Real.pi * R * D) := hdiff_le
      _ = ENNReal.ofReal (2 * M * D / (m * R)) * ENNReal.ofReal (m * Real.pi * R ^ 2) := by
          rw [← ENNReal.ofReal_mul (by have := hφ.hm; positivity)]
          congr 1; field_simp [hφ.hm.ne', hR.ne']
      _ ≤ ENNReal.ofReal (2 * M * D / (m * R)) * μ (ball z R) := by gcongr
  have hsplit : μ (ball z R) = μ (ball z (R - D)) + μ (ball z R \ ball z (R - D)) := by
    rw [← measure_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball),
      Set.union_sdiff_cancel hsub]
  have hfin : μ (ball z R \ ball z (R - D)) ≠ ⊤ :=
    (hdiff_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hpos : 0 < 1 - 2 * M * D / (m * R) := by
    rw [sub_pos, div_lt_one (mul_pos hφ.hm hR)]
    nlinarith [(div_lt_iff₀ hφ.hm).1 hR_big]
  have hsum : ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) +
      ENNReal.ofReal (2 * M * D / (m * R)) * μ (ball z R) = μ (ball z R) := by
    rw [← add_mul, ← ENNReal.ofReal_add hpos.le (by have := hφ.hm; positivity)]
    rw [sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have hle' : ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) +
      μ (ball z R \ ball z (R - D)) ≤
      μ (ball z (R - D)) + μ (ball z R \ ball z (R - D)) := by
    calc ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) + μ (ball z R \ ball z (R - D))
        ≤ ENNReal.ofReal (1 - 2 * M * D / (m * R)) * μ (ball z R) +
            ENNReal.ofReal (2 * M * D / (m * R)) * μ (ball z R) := add_le_add_right hratio _
      _ = μ (ball z (R - D)) + μ (ball z R \ ball z (R - D)) := hsum.trans hsplit
  exact (ENNReal.add_le_add_iff_right hfin).1 hle'

/-- Strip/rectangle construction (p. 258): for every `c > 0`, there is a uniformly separated set
`Λ ⊆ ℂ` with `D^-_φ(Λ) = D^+_φ(Λ) = 1 / c`. -/
theorem exists_separated_with_density {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 < c) :
    ∃ Λ : Set ℂ, IsSeparated Λ ∧
      lowerDensity μ Λ = ENNReal.ofReal c⁻¹ ∧ upperDensity μ Λ = ENNReal.ofReal c⁻¹ := by
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  choose hbij hmono using fun k : ℤ ↦ stripMass_bijective hφ k
  let e : ℤ → (ℝ ≃ ℝ) := fun k ↦ Equiv.ofBijective (stripMass μ k) (hbij k)
  have he_mono : ∀ k, StrictMono (e k).symm := fun k a b hab ↦ by
    by_contra hba
    have hle : (e k).symm b ≤ (e k).symm a := not_lt.1 hba
    have h1 := (hmono k).monotone hle
    change (e k) ((e k).symm b) ≤ (e k) ((e k).symm a) at h1
    simp only [Equiv.apply_symm_apply] at h1
    linarith
  let y : ℤ → ℤ → ℝ := fun k j ↦ (e k).symm ((j : ℝ) * c)
  have hy_lt : ∀ k j : ℤ, y k j < y k (j + 1) := fun k j ↦ by
    apply he_mono k
    push_cast; linarith
  have hy_mass : ∀ k j : ℤ, μ (stripRect k (y k j) (y k (j + 1))) = ENNReal.ofReal c := fun k j ↦ by
    have hto : (μ (stripRect k (y k j) (y k (j + 1)))).toReal = c := by
      rw [← stripMass_sub hφ k (hy_lt k j).le]
      change (e k) (y k (j + 1)) - (e k) (y k j) = c
      simp only [y, Equiv.apply_symm_apply, Int.cast_add, Int.cast_one]
      ring
    rw [← ENNReal.ofReal_toReal (mu_stripRect_ne_top hφ k (y k j) (y k (j + 1))), hto]
  have hy_ht : ∀ k j : ℤ, c / M ≤ y k (j + 1) - y k j ∧ y k (j + 1) - y k j ≤ c / m :=
    fun k j ↦ by
      have hbd := stripMass_bounds hφ k (hy_lt k j).le
      have hdiff : stripMass μ k (y k (j + 1)) - stripMass μ k (y k j) = c := by
        change (e k) (y k (j + 1)) - (e k) (y k j) = c
        simp only [y, Equiv.apply_symm_apply, Int.cast_add, Int.cast_one]
        ring
      rw [hdiff] at hbd
      exact ⟨(div_le_iff₀ hM).2 (by linarith [hbd.2]), (le_div_iff₀ hφ.hm).2 (by linarith [hbd.1])⟩
  let Q : ℤ × ℤ → Set ℂ := fun p ↦ stripRect p.1 (y p.1 p.2) (y p.1 (p.2 + 1))
  let lam : ℤ × ℤ → ℂ := fun p ↦ ⟨(p.1 : ℝ) + 1 / 2, (y p.1 p.2 + y p.1 (p.2 + 1)) / 2⟩
  let Λ : Set ℂ := Set.range lam
  let D₀ : ℝ := 1 + c / m
  have hD₀ : 0 < D₀ := by have := hφ.hm; positivity
  have hQ_diam : ∀ p, ∀ w ∈ Q p, dist w (lam p) < D₀ := fun ⟨k, j⟩ w hw ↦ by
    rw [dist_eq_norm]
    have hre : |(w - lam (k, j)).re| ≤ 1 / 2 := by
      rw [sub_re, abs_le]; constructor <;> dsimp [lam] <;> linarith [hw.1, hw.2.1]
    have him : |(w - lam (k, j)).im| ≤ c / (2 * m) := by
      rw [sub_im, abs_le]
      have hht := (hy_ht k j).2
      constructor <;> dsimp [lam] <;>
        linarith [hw.2.2.1, hw.2.2.2, show c / (2 * m) = (c / m) / 2 by ring]
    have hhalf_c : c / (2 * m) = (c / m) / 2 := by ring
    calc ‖w - lam (k, j)‖ ≤ |(w - lam (k, j)).re| + |(w - lam (k, j)).im| :=
          norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + c / (2 * m) := add_le_add hre him
      _ < 1 + c / m := by linarith [div_pos hc hφ.hm]
  have hQ_disj : Pairwise (fun p q ↦ Disjoint (Q p) (Q q)) := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rcases ne_or_eq k₁ k₂ with hk | rfl
    · have hlt : k₁ + 1 ≤ k₂ ∨ k₂ + 1 ≤ k₁ := by omega
      rcases hlt with h12 | h21
      · have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h12
        linarith [hw₁.2.1, hw₂.1]
      · have h2 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h21
        linarith [hw₂.2.1, hw₁.1]
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
      have hlt : j₁ + 1 ≤ j₂ ∨ j₂ + 1 ≤ j₁ := by omega
      rcases hlt with h12 | h21
      · have h1 : y k₁ (j₁ + 1) ≤ y k₁ j₂ := (he_mono k₁).monotone (by
          have hle : ((j₁ + 1 : ℤ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast h12
          exact mul_le_mul_of_nonneg_right hle hc.le)
        linarith [hw₁.2.2.2, hw₂.2.2.1]
      · have h2 : y k₁ (j₂ + 1) ≤ y k₁ j₁ := (he_mono k₁).monotone (by
          have hle : ((j₂ + 1 : ℤ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast h21
          exact mul_le_mul_of_nonneg_right hle hc.le)
        linarith [hw₂.2.2.2, hw₁.2.2.1]
  have hQ_cover : ∀ w : ℂ, ∃ p : ℤ × ℤ, w ∈ Q p := fun w ↦ by
    set k : ℤ := ⌊w.re⌋
    set j : ℤ := ⌊stripMass μ k w.im / c⌋
    refine ⟨(k, j), Int.floor_le w.re, Int.lt_floor_add_one w.re, ?_, ?_⟩
    · have hj1 : (j : ℝ) * c ≤ stripMass μ k w.im := (le_div_iff₀ hc).1 (Int.floor_le _)
      change (e k).symm ((j : ℝ) * c) ≤ w.im
      rw [← (e k).symm_apply_apply w.im]
      exact (he_mono k).monotone hj1
    · have hj2 : stripMass μ k w.im < ((j : ℝ) + 1) * c :=
        (div_lt_iff₀ hc).1 (Int.lt_floor_add_one _)
      change w.im < (e k).symm (((j + 1 : ℤ) : ℝ) * c)
      rw [← (e k).symm_apply_apply w.im]
      exact he_mono k (by push_cast; exact hj2)
  have hlam_sep : ∀ p q : ℤ × ℤ, p ≠ q → min 1 (c / M) ≤ dist (lam p) (lam q) := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
    rw [dist_eq_norm]
    rcases ne_or_eq k₁ k₂ with hk | rfl
    · refine (min_le_left _ _).trans ?_
      refine le_trans ?_ (Complex.abs_re_le_norm (lam (k₁, j₁) - lam (k₂, j₂)))
      rw [sub_re]
      have hlt : k₁ + 1 ≤ k₂ ∨ k₂ + 1 ≤ k₁ := by omega
      rcases hlt with h12 | h21
      · have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h12
        calc (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by linarith
          _ = (lam (k₂, j₂)).re - (lam (k₁, j₁)).re := by dsimp [lam]; ring
          _ ≤ |(lam (k₁, j₁)).re - (lam (k₂, j₂)).re| := by
            rw [abs_sub_comm]; exact le_abs_self _
      · have h2 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h21
        calc (1 : ℝ) ≤ (k₁ : ℝ) - (k₂ : ℝ) := by linarith
          _ = (lam (k₁, j₁)).re - (lam (k₂, j₂)).re := by dsimp [lam]; ring
          _ ≤ |(lam (k₁, j₁)).re - (lam (k₂, j₂)).re| := le_abs_self _
    · refine (min_le_right _ _).trans ?_
      refine le_trans ?_ (Complex.abs_im_le_norm (lam (k₁, j₁) - lam (k₁, j₂)))
      rw [sub_im]
      have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
      have hlt : j₁ + 1 ≤ j₂ ∨ j₂ + 1 ≤ j₁ := by omega
      rcases hlt with h12 | h21
      · have h1 : y k₁ (j₁ + 1) ≤ y k₁ j₂ := (he_mono k₁).monotone (by
          have hle : ((j₁ + 1 : ℤ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast h12
          exact mul_le_mul_of_nonneg_right hle hc.le)
        have hht1 := (hy_ht k₁ j₁).1
        have hht2 := (hy_ht k₁ j₂).1
        calc c / M = (c / M) / 2 + (c / M) / 2 := by ring
          _ ≤ (lam (k₁, j₂)).im - (lam (k₁, j₁)).im := by dsimp [lam]; linarith
          _ ≤ |(lam (k₁, j₁)).im - (lam (k₁, j₂)).im| := by
            rw [abs_sub_comm]; exact le_abs_self _
      · have h2 : y k₁ (j₂ + 1) ≤ y k₁ j₁ := (he_mono k₁).monotone (by
          have hle : ((j₂ + 1 : ℤ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast h21
          exact mul_le_mul_of_nonneg_right hle hc.le)
        have hht1 := (hy_ht k₁ j₁).1
        have hht2 := (hy_ht k₁ j₂).1
        calc c / M = (c / M) / 2 + (c / M) / 2 := by ring
          _ ≤ (lam (k₁, j₁)).im - (lam (k₁, j₂)).im := by dsimp [lam]; linarith
          _ ≤ |(lam (k₁, j₁)).im - (lam (k₁, j₂)).im| := le_abs_self _
  have hlam_inj : Function.Injective lam := fun p q hpq ↦ by
    by_contra hne
    have h1 := hlam_sep p q hne
    rw [hpq, dist_self] at h1
    linarith [lt_min one_pos (div_pos hc hM)]
  have hsep : IsSeparated Λ := by
    refine ⟨min 1 (c / M), lt_min one_pos (div_pos hc hM), ?_⟩
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    exact hlam_sep p q fun h ↦ hpq (congrArg lam h)
  have hJ_fin : ∀ (z : ℂ) (R : ℝ), {p : ℤ × ℤ | lam p ∈ ball z R}.Finite := fun z R ↦ by
    have hsub : lam '' {p : ℤ × ℤ | lam p ∈ ball z R} ⊆ Λ ∩ ball z R := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨⟨p, rfl⟩, hp⟩
    exact ((BOC.IsSeparated.finite_inter_ball hsep z R).subset hsub).of_finite_image hlam_inj.injOn
  have hcard_eq : ∀ (z : ℂ) (R : ℝ),
      ((Λ ∩ ball z R).encard : ℝ≥0∞) = ((hJ_fin z R).toFinset.card : ℝ≥0∞) := fun z R ↦ by
    have himg : (hJ_fin z R).toFinset.image lam =
        (BOC.IsSeparated.finite_inter_ball hsep z R).toFinset := by
      ext w; simp only [Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, rfl⟩, hp⟩
      · rintro ⟨⟨p, rfl⟩, hp⟩; exact ⟨p, hp, rfl⟩
    rw [(BOC.IsSeparated.finite_inter_ball hsep z R).encard_eq_coe_toFinset_card, ← himg,
      Finset.card_image_of_injective _ hlam_inj]
    simp
  have hupper : upperDensity μ Λ ≤ ENNReal.ofReal c⁻¹ := by
    have hbound : ∀ δ : ℝ, 0 < δ → upperDensity μ Λ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 + δ) :=
      fun δ hδ ↦ by
        have htend : Tendsto (fun R : ℝ ↦ (M / m) * (2 * D₀ / R + D₀ ^ 2 / R ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun R : ℝ ↦ 2 * D₀ / R) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h2 : Tendsto (fun R : ℝ ↦ D₀ ^ 2 / R ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa using (h1.add h2).const_mul (M / m)
        have hev : ∀ᶠ R : ℝ in atTop,
            (⨆ z : ℂ, densityQuot μ Λ R z) ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 + δ) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ), htend.eventually (gt_mem_nhds hδ)]
            with R hR hα
          refine iSup_le fun z ↦ ?_
          set J := (hJ_fin z R).toFinset
          have hsub_ball : (⋃ p ∈ J, Q p) ⊆ ball z (R + D₀) := by
            refine Set.iUnion₂_subset fun p hp w hw ↦ ?_
            have hpJ : lam p ∈ ball z R := by simpa [J] using hp
            rw [mem_ball] at hpJ ⊢
            linarith [dist_triangle w (lam p) z, hQ_diam p w hw, hpJ]
          have hsum_mass : ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞) ≤
              μ (ball z (R + D₀)) := by
            calc ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞)
                = (J.card : ℝ≥0∞) * ENNReal.ofReal c := by rw [hcard_eq z R, mul_comm]
              _ = ∑ p ∈ J, μ (Q p) := by
                  rw [Finset.sum_congr rfl fun p _ ↦ hy_mass p.1 p.2, Finset.sum_const,
                    nsmul_eq_mul]
              _ = μ (⋃ p ∈ J, Q p) := by
                  rw [measure_biUnion_finset (hQ_disj.set_pairwise _)
                    (fun p _ ↦ measurableSet_stripRect p.1 _ _)]
              _ ≤ μ (ball z (R + D₀)) := measure_mono hsub_ball
          obtain ⟨hμ_pos, hμ_top⟩ := mu_ball_pos_ne_top hφ z hR
          have hquot : densityQuot μ Λ R z ≤
              ENNReal.ofReal c⁻¹ *
                ENNReal.ofReal (1 + (M / m) * (2 * D₀ / R + D₀ ^ 2 / R ^ 2)) := by
            unfold densityQuot
            calc ((Λ ∩ ball z R).encard : ℝ≥0∞) / μ (ball z R)
                = (ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞))) /
                    μ (ball z R) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
                    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
              _ ≤ (ENNReal.ofReal c⁻¹ * μ (ball z (R + D₀))) / μ (ball z R) := by gcongr
              _ ≤ (ENNReal.ofReal c⁻¹ *
                    (ENNReal.ofReal (1 + (M / m) * (2 * D₀ / R + D₀ ^ 2 / R ^ 2)) *
                      μ (ball z R))) / μ (ball z R) := by
                  gcongr; exact mu_ball_add_le hφ z hR hD₀.le
              _ = ENNReal.ofReal c⁻¹ *
                    ENNReal.ofReal (1 + (M / m) * (2 * D₀ / R + D₀ ^ 2 / R ^ 2)) := by
                  rw [← mul_assoc, div_eq_mul_inv, mul_assoc,
                    ENNReal.mul_inv_cancel hμ_pos.ne' hμ_top, mul_one]
          exact hquot.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith))
            zero_le)
        exact limsup_le_of_le (by isBoundedDefault) hev
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal c⁻¹)) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        simpa [ENNReal.ofReal_one, Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
      simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.one_ne_top) h2
        (Or.inl one_ne_zero)
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hbound (1 / ((n : ℝ) + 1))
      (by positivity))
  have hlower : ENNReal.ofReal c⁻¹ ≤ lowerDensity μ Λ := by
    have hbound : ∀ δ : ℝ, 0 < δ →
        ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - δ) ≤ lowerDensity μ Λ := fun δ hδ0 ↦ by
      have htend : Tendsto (fun R : ℝ ↦ 2 * M * D₀ / (m * R)) atTop (𝓝 0) := by
        have : (fun R : ℝ ↦ 2 * M * D₀ / (m * R)) = fun R ↦ (2 * M * D₀ / m) * (1 / R) := by
          ext R; ring
        rw [this]
        simpa using (tendsto_const_nhds (x := 2 * M * D₀ / m)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      have hev : ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - δ) ≤ ⨅ z : ℂ, densityQuot μ Λ R z := by
        filter_upwards [eventually_gt_atTop D₀, eventually_gt_atTop (2 * M * D₀ / m),
          htend.eventually (gt_mem_nhds hδ0)] with R hRD hRm hα
        have hR : 0 < R := hD₀.trans hRD
        refine le_iInf fun z ↦ ?_
        set J := (hJ_fin z R).toFinset
        have hball_sub : ball z (R - D₀) ⊆ ⋃ p ∈ J, Q p := by
          intro w hw
          obtain ⟨p, hwp⟩ := hQ_cover w
          refine Set.mem_iUnion₂.2 ⟨p, ?_, hwp⟩
          simp only [J, Set.Finite.mem_toFinset, mem_ofPred_eq, mem_ball]
          rw [mem_ball] at hw
          calc dist (lam p) z ≤ dist (lam p) w + dist w z := dist_triangle _ _ _
            _ = dist w (lam p) + dist w z := by rw [dist_comm]
            _ < D₀ + (R - D₀) := add_lt_add (hQ_diam p w hwp) hw
            _ = R := by ring
        have hmass_le : μ (ball z (R - D₀)) ≤
            ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞) := by
          calc μ (ball z (R - D₀)) ≤ μ (⋃ p ∈ J, Q p) := measure_mono hball_sub
            _ = ∑ p ∈ J, μ (Q p) :=
                measure_biUnion_finset (hQ_disj.set_pairwise _)
                  (fun p _ ↦ measurableSet_stripRect p.1 _ _)
            _ = (J.card : ℝ≥0∞) * ENNReal.ofReal c := by
                rw [Finset.sum_congr rfl fun p _ ↦ hy_mass p.1 p.2, Finset.sum_const, nsmul_eq_mul]
            _ = ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞) := by
                rw [hcard_eq z R, mul_comm]
        obtain ⟨hμ_pos, hμ_top⟩ := mu_ball_pos_ne_top hφ z hR
        calc ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - δ)
            ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - 2 * M * D₀ / (m * R)) := by gcongr
          _ = (ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (1 - 2 * M * D₀ / (m * R)) * μ (ball z R))) /
                μ (ball z R) := by
              conv_rhs =>
                rw [← mul_assoc, div_eq_mul_inv, mul_assoc,
                  ENNReal.mul_inv_cancel hμ_pos.ne' hμ_top, mul_one]
          _ ≤ (ENNReal.ofReal c⁻¹ * μ (ball z (R - D₀))) / μ (ball z R) := by
              gcongr; exact mu_ball_sub_ge hφ z hD₀.le hRD hRm
          _ ≤ (ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ((Λ ∩ ball z R).encard : ℝ≥0∞))) /
                μ (ball z R) := by gcongr
          _ = densityQuot μ Λ R z := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
                ENNReal.ofReal_one, one_mul]; rfl
      exact le_liminf_of_le (by isBoundedDefault) hev
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)))
        atTop (𝓝 (ENNReal.ofReal c⁻¹)) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
        simpa [ENNReal.ofReal_one, Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
      simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.one_ne_top) h2
        (Or.inl one_ne_zero)
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
      hbound (1 / ((n : ℝ) + 2)) (by positivity))
  have hle := lowerDensity_le_upperDensity μ Λ
  exact ⟨Λ, hsep, le_antisymm (hle.trans hupper) hlower, le_antisymm hupper (hlower.trans hle)⟩

/-! ### Section 2: Bridge to `BOC` and `p = 2` sufficiency -/

private lemma fockNorm_two_sq_eq_boc {ψ : ℂ → ℝ} (hψ : Continuous ψ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    (fockNorm ψ 2 f) ^ 2 = BOC.fockNormSq (fun z ↦ 2 * ψ z) f := by
  have hg : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) volume :=
    hf.mul (Complex.continuous_ofReal.comp hψ.neg.rexp).aestronglyMeasurable
  simp only [fockNorm, show (2 : ℝ≥0∞) ≠ ∞ by norm_num, ↓reduceIte]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  congr 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_two]
  dsimp only; congr 2; ring

private lemma seqNorm_two_sq_eq_boc (ψ : ℂ → ℝ) (Γ : Set ℂ) (a : ℂ → ℂ) :
    (seqNorm ψ 2 Γ a) ^ 2 = BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ a := by
  simp only [seqNorm, show (2 : ℝ≥0∞) ≠ ∞ by norm_num, ↓reduceIte, ENNReal.toReal_ofNat,
    one_div]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine tsum_congr fun γ ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  dsimp only; congr 1
  rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_two]
  congr 2; ring

private lemma memFock_two_iff_boc {ψ : ℂ → ℝ} (hψ : Continuous ψ) (f : ℂ → ℂ) :
    MemFock ψ 2 f ↔ BOC.MemFock (fun z ↦ 2 * ψ z) f := by
  constructor <;> rintro ⟨hd, hn⟩ <;> refine ⟨hd, ?_⟩
  · rw [← fockNorm_two_sq_eq_boc hψ hd.continuous.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hn
  · rw [← fockNorm_two_sq_eq_boc hψ hd.continuous.aestronglyMeasurable] at hn
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hn
    simp at hn

private lemma isInterpolating_two_iff_boc {ψ : ℂ → ℝ} (hψ : Continuous ψ) (Γ : Set ℂ) :
    IsInterpolating ψ 2 Γ ↔ BOC.IsInterpolating (fun z ↦ 2 * ψ z) Γ := by
  constructor <;> intro h a ha
  · have ha' : seqNorm ψ 2 Γ a < ∞ := by
      have hsq : (seqNorm ψ 2 Γ a) ^ 2 < ∞ := by rw [seqNorm_two_sq_eq_boc]; exact ha
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hsq; simp at hsq
    obtain ⟨f, hf, hfa⟩ := h a ha'
    exact ⟨f, (memFock_two_iff_boc hψ f).1 hf, hfa⟩
  · have ha' : BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ a < ∞ := by
      rw [← seqNorm_two_sq_eq_boc]; exact ENNReal.pow_lt_top ha
    obtain ⟨f, hf, hfa⟩ := h a ha'
    exact ⟨f, (memFock_two_iff_boc hψ f).2 hf, hfa⟩

private lemma isSampling_two_iff_boc {ψ : ℂ → ℝ} (hψ : Continuous ψ) (Γ : Set ℂ) :
    IsSampling ψ 2 Γ ↔ BOC.IsSampling (fun z ↦ 2 * ψ z) Γ := by
  constructor
  · rintro ⟨C, hC, hS⟩
    refine ⟨(C ^ 2)⁻¹, C ^ 2, by positivity, fun h hh ↦ ?_⟩
    have hh' := (memFock_two_iff_boc hψ h).2 hh
    obtain ⟨h1, h2⟩ := hS h hh'
    have h1' := h1 (by norm_num)
    have hsq1 : ((C : ℝ≥0∞)⁻¹ * seqNorm ψ 2 Γ h) ^ 2 ≤ (fockNorm ψ 2 h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1' 2
    have hsq2 : (fockNorm ψ 2 h) ^ 2 ≤ ((C : ℝ≥0∞) * seqNorm ψ 2 Γ h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, fockNorm_two_sq_eq_boc hψ hh.1.continuous.aestronglyMeasurable,
      seqNorm_two_sq_eq_boc] at hsq1 hsq2
    have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC.ne'
    have hC_top : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hC2_0 : (C : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 hC0
    have hC2_top : (C : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hC_top
    constructor
    · rw [ENNReal.coe_inv (pow_ne_zero 2 hC.ne'), ENNReal.coe_pow]
      calc ((C : ℝ≥0∞) ^ 2)⁻¹ * BOC.fockNormSq (fun z ↦ 2 * ψ z) h
          ≤ ((C : ℝ≥0∞) ^ 2)⁻¹ * ((C : ℝ≥0∞) ^ 2 * BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ h) := by
            gcongr
        _ = BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ h := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hC2_0 hC2_top, one_mul]
    · rw [ENNReal.coe_pow]
      calc BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ h
          = (C : ℝ≥0∞) ^ 2 * (((C : ℝ≥0∞)⁻¹) ^ 2 * BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ h) := by
            rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hC0 hC_top, one_pow, one_mul]
        _ ≤ (C : ℝ≥0∞) ^ 2 * BOC.fockNormSq (fun z ↦ 2 * ψ z) h := by gcongr
  · rintro ⟨A, B, hA, hS⟩
    let C₀ : ℝ := max (Real.sqrt (A : ℝ)⁻¹) (max (Real.sqrt (B : ℝ)) 1)
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
    let C : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
    have hC_pos : 0 < C := hC₀_pos
    have hAC : (A : ℝ≥0∞)⁻¹ ≤ (C : ℝ≥0∞) ^ 2 := by
      rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_pow C.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal (p := A)]
      rw [← ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 hA)]
      apply ENNReal.ofReal_le_ofReal
      calc (A : ℝ)⁻¹ = (Real.sqrt (A : ℝ)⁻¹) ^ 2 := (Real.sq_sqrt (inv_nonneg.2 A.coe_nonneg)).symm
        _ ≤ C₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
    have hBC : (B : ℝ≥0∞) ≤ (C : ℝ≥0∞) ^ 2 := by
      rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_pow C.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal (p := B)]
      apply ENNReal.ofReal_le_ofReal
      calc (B : ℝ) = (Real.sqrt (B : ℝ)) ^ 2 := (Real.sq_sqrt B.coe_nonneg).symm
        _ ≤ C₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
            ((le_max_left _ _).trans (le_max_right _ _)) 2
    refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hS f ((memFock_two_iff_boc hψ f).1 hf)
    rw [← fockNorm_two_sq_eq_boc hψ hf.1.continuous.aestronglyMeasurable,
      ← seqNorm_two_sq_eq_boc] at h1 h2
    have hsq_low : (seqNorm ψ 2 Γ f) ^ 2 ≤ ((C : ℝ≥0∞) * fockNorm ψ 2 f) ^ 2 := by
      calc (seqNorm ψ 2 Γ f) ^ 2 ≤ (B : ℝ≥0∞) * (fockNorm ψ 2 f) ^ 2 := h2
        _ ≤ (C : ℝ≥0∞) ^ 2 * (fockNorm ψ 2 f) ^ 2 := by gcongr
        _ = ((C : ℝ≥0∞) * fockNorm ψ 2 f) ^ 2 := (mul_pow _ _ _).symm
    have hsq_up : (fockNorm ψ 2 f) ^ 2 ≤ ((C : ℝ≥0∞) * seqNorm ψ 2 Γ f) ^ 2 := by
      calc (fockNorm ψ 2 f) ^ 2
          = (A : ℝ≥0∞)⁻¹ * ((A : ℝ≥0∞) * (fockNorm ψ 2 f) ^ 2) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hA.ne')
              ENNReal.coe_ne_top, one_mul]
        _ ≤ (A : ℝ≥0∞)⁻¹ * (seqNorm ψ 2 Γ f) ^ 2 := by gcongr
        _ ≤ (C : ℝ≥0∞) ^ 2 * (seqNorm ψ 2 Γ f) ^ 2 := by gcongr
        _ = ((C : ℝ≥0∞) * seqNorm ψ 2 Γ f) ^ 2 := (mul_pow _ _ _).symm
    have hsqrt : ∀ a b : ℝ≥0∞, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b hab ↦ by
      have h := ENNReal.rpow_le_rpow hab (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← ENNReal.rpow_two a, ← ENNReal.rpow_two b, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num), ENNReal.rpow_one, ENNReal.rpow_one] at h
    refine ⟨fun _ ↦ ?_, hsqrt _ _ hsq_up⟩
    calc (C : ℝ≥0∞)⁻¹ * seqNorm ψ 2 Γ f ≤ (C : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * fockNorm ψ 2 f) := by
          gcongr; exact hsqrt _ _ hsq_low
      _ = fockNorm ψ 2 f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hC_pos.ne')
            ENNReal.coe_ne_top, one_mul]

private lemma nu_ball_eq_avgLap {ψ : ℂ → ℝ} {m M : ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hm : 0 < m)
    (hbounds : ∀ z, m ≤ paperLap ψ z ∧ paperLap ψ z ≤ M) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    let ν := volume.withDensity fun w ↦ ENNReal.ofReal (paperLap ψ w)
    2 * m ≤ BOC.avgLap (fun w ↦ 2 * ψ w) z r ∧
      (ν (ball z r)).toReal = (Real.pi * r ^ 2 / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r ∧
      ν (ball z r) ≠ ⊤ := by
  intro ν
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hlap_cont : Continuous (paperLap ψ) :=
    continuousOn_univ.mp (BOC.continuousOn_lap isOpen_univ hψ2.contDiffOn)
  have hint : IntegrableOn (paperLap ψ) (ball z r) :=
    (hlap_cont.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hν_eq : ν (ball z r) = ENNReal.ofReal (∫ w in ball z r, paperLap ψ w) := by
    rw [withDensity_apply _ measurableSet_ball, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun w ↦ hm.le.trans (hbounds w).1)]
  have hν_ne_top : ν (ball z r) ≠ ⊤ := by rw [hν_eq]; exact ENNReal.ofReal_ne_top
  have havg_eq : BOC.avgLap (fun w ↦ 2 * ψ w) z r =
      (2 / (Real.pi * r ^ 2)) * ∫ w in ball z r, paperLap ψ w := by
    unfold BOC.avgLap
    have heq : ∀ w, BOC.lap (fun u ↦ 2 * ψ u) w = 2 * paperLap ψ w := fun w ↦ by
      rw [BOC.lap_const_mul 2 (hψ2.contDiffAt), paperLap_eq_boc_lap]
    simp_rw [heq, integral_const_mul]
    ring
  have hlow : 2 * m ≤ BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
    rw [havg_eq]
    have hmono : ∫ _ in ball z r, m ≤ ∫ w in ball z r, paperLap ψ w :=
      setIntegral_mono_on integrableOn_const hint measurableSet_ball fun w _ ↦ (hbounds w).1
    rw [setIntegral_const, smul_eq_mul, measureReal_def, BOC.volume_ball_complex z hr.le,
      ENNReal.toReal_ofReal (by positivity)] at hmono
    calc 2 * m = (2 / (Real.pi * r ^ 2)) * (Real.pi * r ^ 2 * m) := by
          field_simp [Real.pi_pos.ne', hr.ne']
      _ ≤ (2 / (Real.pi * r ^ 2)) * ∫ w in ball z r, paperLap ψ w := by gcongr
  have htoReal : (ν (ball z r)).toReal =
      (Real.pi * r ^ 2 / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
    rw [hν_eq, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball
      fun w _ ↦ hm.le.trans (hbounds w).1), havg_eq]
    field_simp [Real.pi_pos.ne', hr.ne']
  exact ⟨hlow, htoReal, hν_ne_top⟩

/-- Sufficiency of `D^+_φ(Γ) < 2/π` for interpolation in `𝓕^2_φ` (via `BOC.theorem2a` = [1,
Theorem 2a] on the smooth mollification `2ψ`). -/
theorem isInterpolating_two_of_upperDensity_lt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hd : upperDensity μ Γ < criticalDensity) :
    IsInterpolating φ 2 Γ := by
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, hGood, hdens⟩ := exists_smooth_mollification hφ one_pos
  set ν := volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)
  have hdν : upperDensity ν Γ < criticalDensity := by rwa [(hdens Γ).2]
  obtain ⟨b, hb1, hb2⟩ := exists_between hdν
  have hb_top : b ≠ ⊤ := (hb2.trans (by simp [criticalDensity] : criticalDensity < ⊤)).ne
  set η : ℝ := 2 / Real.pi - b.toReal
  have hη : 0 < η := by
    have hlt : b.toReal < 2 / Real.pi := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb2
      simpa [criticalDensity, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi)] using this
    linarith
  have hb_eq : b = ENNReal.ofReal (2 / Real.pi - η) := by
    simp only [η, sub_sub_cancel, ENNReal.ofReal_toReal hb_top]
  have hev := eventually_lt_of_limsup_lt (hb_eq ▸ hb1)
  obtain ⟨r, hr, hr1⟩ := (hev.and (eventually_gt_atTop (1 : ℝ))).exists
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hthin : BOC.IsThinAvg (fun z ↦ 2 * ψ z) Γ := by
    refine ⟨r, hr_pos, Real.pi * m * η, by have := hφ.hm; positivity, fun z ↦ ?_⟩
    have hfin := BOC.IsSeparated.finite_inter_ball hsep z r
    refine ⟨hfin, ?_⟩
    obtain ⟨havg_ge, hν_toReal, hν_top⟩ := nu_ball_eq_avgLap hψ_cd hφ.hm hψ_lap z hr_pos
    have havg_pos : 0 < BOC.avgLap (fun w ↦ 2 * ψ w) z r := by linarith [hφ.hm]
    have hν_pos : 0 < (ν (ball z r)).toReal := by rw [hν_toReal]; positivity
    have hq_lt : densityQuot ν Γ r z < ENNReal.ofReal (2 / Real.pi - η) :=
      (le_iSup (fun w ↦ densityQuot ν Γ r w) z).trans_lt hr
    have hq_real : ((Γ ∩ ball z r).ncard : ℝ) / (ν (ball z r)).toReal < 2 / Real.pi - η := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hq_lt
      have henc : ((Γ ∩ ball z r).encard : ℝ≥0∞) = ENNReal.ofReal ((Γ ∩ ball z r).ncard : ℝ) := by
        rw [hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin,
          ENNReal.ofReal_natCast]
        simp
      rw [densityQuot, henc, ← ENNReal.ofReal_toReal hν_top,
        ← ENNReal.ofReal_div_of_pos hν_pos, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1.trans_eq (ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := b)]))
    have hdiv : ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 <
        (Real.pi / 2) * (2 / Real.pi - η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
      have h1 := mul_lt_mul_of_pos_right hq_real (by positivity :
        0 < Real.pi / 2 * BOC.avgLap (fun w ↦ 2 * ψ w) z r)
      have hEq : ((Γ ∩ ball z r).ncard : ℝ) / (ν (ball z r)).toReal *
          (Real.pi / 2 * BOC.avgLap (fun w ↦ 2 * ψ w) z r) =
          ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 := by
        rw [hν_toReal]; field_simp [Real.pi_pos.ne', hr_pos.ne', havg_pos.ne']
      rw [hEq] at h1; linarith
    have hrhs : (Real.pi / 2) * (2 / Real.pi - η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r ≤
        BOC.avgLap (fun w ↦ 2 * ψ w) z r - Real.pi * m * η := by
      have hexp : (Real.pi / 2) * (2 / Real.pi - η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r =
          BOC.avgLap (fun w ↦ 2 * ψ w) z r -
            (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
        field_simp [Real.pi_pos.ne']
      rw [hexp]
      have h2m : Real.pi * m * η ≤ (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
        calc Real.pi * m * η = (Real.pi * η / 2) * (2 * m) := by ring
          _ ≤ (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by gcongr
      linarith
    exact hdiv.trans_le hrhs
  have hI_boc : BOC.IsInterpolating (fun z ↦ 2 * ψ z) Γ :=
    BOC.theorem2a (fun z ↦ 2 * ψ z) hGood Γ hsep hthin
  have hI_ψ : IsInterpolating ψ 2 Γ :=
    (isInterpolating_two_iff_boc hψ_cd.continuous Γ).2 hI_boc
  refine (isInterpolating_iff_of_abs_sub_le (C := M) hφ.subharmonic.continuous.measurable
    hψ_cd.continuous.measurable (fun z ↦ ?_) 2 Γ).2 hI_ψ
  rw [abs_sub_comm, abs_of_nonneg (hψ_sub z).1]
  simpa only [one_pow, mul_one] using (hψ_sub z).2

/-- Sufficiency of `D^-_φ(Γ) > 2/π` for sampling in `𝓕^2_φ` (via `BOC.theorem2b` = [1,
Theorem 2b] on the smooth mollification `2ψ`). -/
theorem isSampling_two_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hd : criticalDensity < lowerDensity μ Γ) :
    IsSampling φ 2 Γ := by
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, hGood, hdens⟩ := exists_smooth_mollification hφ one_pos
  set ν := volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)
  have hdν : criticalDensity < lowerDensity ν Γ := by rwa [(hdens Γ).1]
  obtain ⟨b, hb1, hb2⟩ := exists_between hdν
  have hb_top : b ≠ ⊤ := (hb2.trans_le le_top).ne
  set η : ℝ := b.toReal - 2 / Real.pi
  have hη : 0 < η := by
    have hgt : 2 / Real.pi < b.toReal := by
      have := ENNReal.toReal_strict_mono hb_top hb1
      simpa [criticalDensity, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi)] using this
    linarith
  have hb_eq : b = ENNReal.ofReal (2 / Real.pi + η) := by
    simp only [η, add_sub_cancel, ENNReal.ofReal_toReal hb_top]
  have hev := eventually_lt_of_lt_liminf (hb_eq ▸ hb2)
  obtain ⟨r, hr, hr1⟩ := (hev.and (eventually_gt_atTop (1 : ℝ))).exists
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hdense : BOC.IsDenseAvg (fun z ↦ 2 * ψ z) Γ := by
    refine ⟨r, hr_pos, Real.pi * m * η, by have := hφ.hm; positivity, fun z ↦ Or.inr ?_⟩
    have hfin := BOC.IsSeparated.finite_inter_ball hsep z r
    obtain ⟨havg_ge, hν_toReal, hν_top⟩ := nu_ball_eq_avgLap hψ_cd hφ.hm hψ_lap z hr_pos
    have havg_pos : 0 < BOC.avgLap (fun w ↦ 2 * ψ w) z r := by linarith [hφ.hm]
    have hν_pos : 0 < (ν (ball z r)).toReal := by rw [hν_toReal]; positivity
    have hq_gt : ENNReal.ofReal (2 / Real.pi + η) < densityQuot ν Γ r z :=
      hr.trans_le (iInf_le (fun w ↦ densityQuot ν Γ r w) z)
    have hq_real : 2 / Real.pi + η < ((Γ ∩ ball z r).ncard : ℝ) / (ν (ball z r)).toReal := by
      have henc : ((Γ ∩ ball z r).encard : ℝ≥0∞) = ENNReal.ofReal ((Γ ∩ ball z r).ncard : ℝ) := by
        rw [hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin,
          ENNReal.ofReal_natCast]
        simp
      have hq_top : densityQuot ν Γ r z ≠ ⊤ := by
        rw [densityQuot, henc, ← ENNReal.ofReal_toReal hν_top, ← ENNReal.ofReal_div_of_pos hν_pos]
        exact ENNReal.ofReal_ne_top
      have h1 := ENNReal.toReal_strict_mono hq_top hq_gt
      rw [densityQuot, henc, ← ENNReal.ofReal_toReal hν_top,
        ← ENNReal.ofReal_div_of_pos hν_pos, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hdiv : (Real.pi / 2) * (2 / Real.pi + η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r <
        ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right hq_real (by positivity :
        0 < Real.pi / 2 * BOC.avgLap (fun w ↦ 2 * ψ w) z r)
      have hEq : ((Γ ∩ ball z r).ncard : ℝ) / (ν (ball z r)).toReal *
          (Real.pi / 2 * BOC.avgLap (fun w ↦ 2 * ψ w) z r) =
          ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 := by
        rw [hν_toReal]; field_simp [Real.pi_pos.ne', hr_pos.ne', havg_pos.ne']
      rw [hEq] at h1; linarith
    have hlhs : BOC.avgLap (fun w ↦ 2 * ψ w) z r + Real.pi * m * η ≤
        (Real.pi / 2) * (2 / Real.pi + η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
      have hexp : (Real.pi / 2) * (2 / Real.pi + η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r =
          BOC.avgLap (fun w ↦ 2 * ψ w) z r +
            (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
        field_simp [Real.pi_pos.ne']
      rw [hexp]
      have h2m : Real.pi * m * η ≤ (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
        calc Real.pi * m * η = (Real.pi * η / 2) * (2 * m) := by ring
          _ ≤ (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by gcongr
      linarith
    exact hlhs.trans_lt hdiv
  have hS_boc : BOC.IsSampling (fun z ↦ 2 * ψ z) Γ :=
    BOC.theorem2b (fun z ↦ 2 * ψ z) hGood Γ hsep hdense
  have hS_ψ : IsSampling ψ 2 Γ :=
    (isSampling_two_iff_boc hψ_cd.continuous Γ).2 hS_boc
  refine (isSampling_iff_of_abs_sub_le (C := M) hφ.subharmonic.continuous.measurable
    hψ_cd.continuous.measurable (fun z ↦ ?_) 2 Γ).2 hS_ψ
  rw [abs_sub_comm, abs_of_nonneg (hψ_sub z).1]
  simpa only [one_pow, mul_one] using (hψ_sub z).2

/-! ### Section 3: Corollary 1 -/

/-- **Corollary 1, sampling part (p. 258):** If `Γ` is a uniformly separated sampling sequence for
`𝓕^2_φ`, then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary1_sampling {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hS : IsSampling φ 2 Γ) :
    criticalDensity ≤ lowerDensity μ Γ := by
  have hstep : ∀ n : ℕ, ENNReal.ofReal (Real.pi / 2 + 1 / ((n : ℝ) + 1))⁻¹ ≤
      lowerDensity μ Γ := fun n ↦ by
    set c : ℝ := Real.pi / 2 + 1 / ((n : ℝ) + 1)
    have hc : 0 < c := by positivity
    obtain ⟨Λ, hsep_Λ, hlow_Λ, hup_Λ⟩ := exists_separated_with_density hφ hc
    have hlt : upperDensity μ Λ < criticalDensity := by
      rw [hup_Λ, criticalDensity, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have hc_gt : Real.pi / 2 < c := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [c]; linarith
      calc c⁻¹ < (Real.pi / 2)⁻¹ := inv_strictAnti₀ (by positivity) hc_gt
        _ = 2 / Real.pi := by rw [inv_div]
    have hI_Λ := isInterpolating_two_of_upperDensity_lt hφ hsep_Λ hlt
    exact hlow_Λ ▸ (lemma4 hφ hI_Λ hsep hS).2
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.pi / 2 + 1 / ((n : ℝ) + 1))⁻¹)
      atTop (𝓝 criticalDensity) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.pi / 2 + 1 / ((n : ℝ) + 1))
        atTop (𝓝 (Real.pi / 2)) := by
      simpa using (tendsto_const_nhds (x := Real.pi / 2)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv : Tendsto (fun n : ℕ ↦ (Real.pi / 2 + 1 / ((n : ℝ) + 1))⁻¹)
        atTop (𝓝 (2 / Real.pi)) := by
      simpa [inv_div] using ht.inv₀ (by positivity)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv
  exact le_of_tendsto' hlim hstep

/-- **Corollary 1, interpolating part (p. 258):** If `Γ` is an interpolating sequence for `𝓕^2_φ`,
then `D^+_φ(Γ) ≤ 2/π`. -/
theorem corollary1_interp {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hI : IsInterpolating φ 2 Γ) :
    upperDensity μ Γ ≤ criticalDensity := by
  have hstep : ∀ n : ℕ, upperDensity μ Γ ≤
      ENNReal.ofReal (Real.pi / 2 - 1 / ((n : ℝ) + 1))⁻¹ := fun n ↦ by
    set c : ℝ := Real.pi / 2 - 1 / ((n : ℝ) + 1)
    have h1n : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    have hc : 0 < c := by dsimp [c]; linarith [Real.pi_gt_three]
    obtain ⟨Λ, hsep_Λ, hlow_Λ, hup_Λ⟩ := exists_separated_with_density hφ hc
    have hgt : criticalDensity < lowerDensity μ Λ := by
      rw [hlow_Λ, criticalDensity, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hc)]
      have hc_lt : c < Real.pi / 2 := by
        simp only [c]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) from by positivity]
      calc 2 / Real.pi = (Real.pi / 2)⁻¹ := by rw [inv_div]
        _ < c⁻¹ := inv_strictAnti₀ hc hc_lt
    have hS_Λ := isSampling_two_of_lowerDensity_gt hφ hsep_Λ hgt
    exact hup_Λ ▸ (lemma4 hφ hI hsep_Λ hS_Λ).1
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.pi / 2 - 1 / ((n : ℝ) + 1))⁻¹)
      atTop (𝓝 criticalDensity) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.pi / 2 - 1 / ((n : ℝ) + 1))
        atTop (𝓝 (Real.pi / 2)) := by
      simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv : Tendsto (fun n : ℕ ↦ (Real.pi / 2 - 1 / ((n : ℝ) + 1))⁻¹)
        atTop (𝓝 (2 / Real.pi)) := by
      simpa [inv_div] using ht.inv₀ (by positivity)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv
  exact ge_of_tendsto' hlim hstep

/-! ### Section 4: Proposition 4 -/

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
  have hmono : Monotone (fun n : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-a * n)) / a)) :=
    fun m n hmn ↦ by
      apply ENNReal.ofReal_le_ofReal
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hexp : Real.exp (-a * n) ≤ Real.exp (-a * m) :=
        Real.exp_le_exp.mpr (by nlinarith [ha])
      exact div_le_div_of_nonneg_right (sub_le_sub_left hexp 1) ha.le
  have hsup_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t)) =
      ENNReal.ofReal (1 / a) := by
    rw [hsup]; simp_rw [hint_eq]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim
  rw [hsup_eq, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1; ring

private lemma prop4_pointwise_cs {Γ : Set ℂ} {φ_ε : ℂ → ℝ} {ε C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (f : ℂ → ℂ) (g : Γ → ℂ)
    (hg_sum : (∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≤ ENNReal.ofReal C₀) (z : ℂ)
    (hfz_enn : ENNReal.ofReal (‖f z‖ * Real.exp (-φ_ε z)) ≤
      ∑' γ : Γ, ENNReal.ofReal (‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2)))) :
    ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ_ε z)) ≤
      ENNReal.ofReal (C₀ ^ 2) * ∑' γ : Γ,
        ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
          Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by
  set RHS := ENNReal.ofReal (C₀ ^ 2) * ∑' γ : Γ,
    ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2))
  have hfin_cs : ∀ s : Finset Γ,
      ∑ γ ∈ s, ENNReal.ofReal (‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2))) ≤ RHS ^ (1 / 2 : ℝ) := fun s ↦ by
    let u : Γ → ℝ := fun γ ↦ Real.sqrt ‖g γ‖
    let v : Γ → ℝ := fun γ ↦
      Real.sqrt ‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) * Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2))
    have huv : ∀ γ, u γ * v γ =
        ‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) * Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2)) := fun γ ↦ by
      dsimp [u, v]; rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hu_sq : ∑ γ ∈ s, u γ ^ 2 ≤ C₀ := by
      have h1 : (∑ γ ∈ s, ENNReal.ofReal ‖g γ‖) ≤ ENNReal.ofReal C₀ :=
        (sum_le_tsum s).trans hg_sum
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _),
        ENNReal.ofReal_le_ofReal_iff hC₀] at h1
      refine le_trans (Finset.sum_le_sum fun γ _ ↦ ?_) h1
      dsimp [u]; rw [Real.sq_sqrt (norm_nonneg _)]
    have hg_pt : ∀ γ : Γ, ‖g γ‖ ≤ C₀ := fun γ ↦ by
      have h1 : ENNReal.ofReal ‖g γ‖ ≤ ENNReal.ofReal C₀ :=
        (le_tsum (fun x ↦ ENNReal.ofReal ‖g x‖) γ).trans hg_sum
      rwa [ENNReal.ofReal_le_ofReal_iff hC₀] at h1
    have hv_sq : ∑ γ ∈ s, v γ ^ 2 ≤ C₀ *
        ∑ γ ∈ s, (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun γ _ ↦ ?_
      dsimp [v]
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _), mul_pow, mul_pow, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul, norm_sub_rev (γ : ℂ) z]
      have heq : ‖f γ‖ ^ 2 * Real.exp (((2 : ℕ) : ℝ) * -φ_ε γ) *
            Real.exp (((2 : ℕ) : ℝ) * (-ε * ‖z - (γ : ℂ)‖ ^ 2)) =
          ‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2) := by
        push_cast; congr 2 <;> ring_nf
      rw [heq]
      exact mul_le_mul_of_nonneg_right (hg_pt γ) (by positivity)
    have hsq_real : (∑ γ ∈ s, u γ * v γ) ^ 2 ≤ C₀ ^ 2 *
        ∑ γ ∈ s, (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by
      calc (∑ γ ∈ s, u γ * v γ) ^ 2
          ≤ (∑ γ ∈ s, u γ ^ 2) * (∑ γ ∈ s, v γ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s u v
        _ ≤ C₀ * (C₀ * ∑ γ ∈ s, (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
              Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2))) :=
            mul_le_mul hu_sq hv_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hC₀
        _ = C₀ ^ 2 * ∑ γ ∈ s, (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
              Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by ring
    have hsq_enn : (∑ γ ∈ s, ENNReal.ofReal (u γ * v γ)) ^ 2 ≤ RHS := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun γ _ ↦ by rw [huv]; positivity),
        ← ENNReal.ofReal_pow (Finset.sum_nonneg fun γ _ ↦ by rw [huv]; positivity)]
      refine (ENNReal.ofReal_le_ofReal hsq_real).trans ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      dsimp only [RHS]; gcongr
      exact sum_le_tsum s
    have hpow := ENNReal.rpow_le_rpow hsq_enn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
      ENNReal.rpow_one] at hpow
    simpa only [huv] using hpow
  have htsum_le : ∑' γ : Γ, ENNReal.ofReal (‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2))) ≤ RHS ^ (1 / 2 : ℝ) :=
    CompleteLattice.summable.tsum_le_of_sum_le hfin_cs
  have hfz_sq := pow_le_pow_left₀ zero_le (hfz_enn.trans htsum_le) 2
  rw [← ENNReal.rpow_two (RHS ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
    ← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_nat_mul] at hfz_sq
  simpa only [show ((2 : ℕ) : ℝ) * (-φ_ε z) = -2 * φ_ε z by ring] using hfz_sq

private lemma isSampling_two_of_pp_and_lower {φ : ℂ → ℝ} {Γ : Set ℂ} {C_PP K : ℝ≥0}
    (hPP : ∀ f : ℂ → ℂ, MemFock φ 2 f → seqNorm φ 2 Γ f ≤ C_PP * fockNorm φ 2 f)
    (hlow : ∀ f : ℂ → ℂ, MemFock φ 2 f → fockNorm φ 2 f ≤ K * seqNorm φ 2 Γ f) :
    IsSampling φ 2 Γ := by
  let C : ℝ≥0 := max (max C_PP 1) K
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos ((le_max_right C_PP 1).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun f hf ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · calc (C : ℝ≥0∞)⁻¹ * seqNorm φ 2 Γ f
        ≤ ((max C_PP 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * seqNorm φ 2 Γ f := by gcongr; exact le_max_left _ _
      _ ≤ ((max C_PP 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * (C_PP * fockNorm φ 2 f) := by gcongr; exact hPP f hf
      _ ≤ ((max C_PP 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * ((max C_PP 1 : ℝ≥0) * fockNorm φ 2 f) := by
          gcongr; exact le_max_left _ _
      _ = fockNorm φ 2 f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel
            (ENNReal.coe_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_right _ _)).ne')
            ENNReal.coe_ne_top, one_mul]
  · exact (hlow f hf).trans (mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.2 (le_max_right _ _)) zero_le)

private lemma prop4_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ)
    (hS : IsSampling φ ∞ Γ) {ε : ℝ} (hε0 : 0 < ε) (hεm : ε < m) :
    IsSampling (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 Γ := by
  set φ_ε : ℂ → ℝ := fun z ↦ φ z - ε * ‖z‖ ^ 2
  obtain ⟨ν_ε, hν_ε, _⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm
  obtain ⟨C_PP, hPP⟩ := plancherel_polya hν_ε hfin (p := 2) (by norm_num) (by norm_num)
  obtain ⟨n_u, Γs, hsep_s, rfl⟩ := hfin
  have hCount_set : (⋃ i, Γs i).Countable :=
    Set.countable_iUnion fun i ↦ BOC.IsSeparated.countable (hsep_s i)
  have : Countable ↥(⋃ i, Γs i) := hCount_set.to_subtype
  have hfin_ball : ∀ R : ℝ, ((⋃ i, Γs i) ∩ ball 0 R).Finite := fun R ↦ by
    rw [Set.iUnion_inter]
    exact Set.finite_iUnion fun i ↦ BOC.IsSeparated.finite_inter_ball (hsep_s i) 0 R
  obtain ⟨C₀, hC₀_pos, hS_zero⟩ := (isSampling_top_iff_zero hφ _).1 hS
  have hrep := exists_l1_reproducing_of_isSamplingZero hφ hfin_ball hS_zero
  obtain ⟨C₁, hC₁_pos, hpt1⟩ := lemma1_pointwise (M - ε) (sub_pos.2 (hεm.trans_le hφ.hmM))
  let K_low : ℝ := (C₀ : ℝ) * Real.sqrt (Real.pi / (2 * ε))
  have hK_low_pos : 0 < K_low := by positivity
  have hlow_bd : ∀ f : ℂ → ℂ, MemFock φ_ε 2 f →
      fockNorm φ_ε 2 f ≤ ENNReal.ofReal K_low * seqNorm φ_ε 2 (⋃ i, Γs i) f := fun f hf ↦ by
    have hpt_z : ∀ z : ℂ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ_ε z)) ≤
        ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ∑' γ : ↥(⋃ i, Γs i),
          ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
            Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := fun z ↦ by
      obtain ⟨g, hg_sum, hg_rep⟩ := hrep z
      let h : ℂ → ℂ := fun w ↦
        f w * Complex.exp (2 * (ε : ℂ) * conj z * w - (ε : ℂ) * (‖z‖ ^ 2 : ℝ))
      have h_norm : ∀ w : ℂ, ‖h w‖ * Real.exp (-φ w) =
          ‖f w‖ * Real.exp (-φ_ε w) * Real.exp (-ε * ‖w - z‖ ^ 2) := fun w ↦ by
        have hre : (2 * (ε : ℂ) * conj z * w - (ε : ℂ) * (‖z‖ ^ 2 : ℝ)).re =
            ε * (‖w‖ ^ 2 - ‖w - z‖ ^ 2) := by
          have hnorm_id : 2 * (conj z * w).re - ‖z‖ ^ 2 = ‖w‖ ^ 2 - ‖w - z‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              ← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Complex.sub_re, Complex.sub_im]
            ring
          have hsub_re : (2 * (ε : ℂ) * conj z * w - (ε : ℂ) * (‖z‖ ^ 2 : ℝ)).re =
              ε * (2 * (conj z * w).re - ‖z‖ ^ 2) := by
            have hmul_eq : 2 * (ε : ℂ) * conj z * w = ((2 * ε : ℝ) : ℂ) * (conj z * w) := by
              push_cast; ring
            rw [hmul_eq, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
              Complex.ofReal_re]
            ring
          rw [hsub_re, hnorm_id]
        rw [norm_mul, Complex.norm_exp, hre, mul_assoc, ← Real.exp_add]
        have hexp : ε * (‖w‖ ^ 2 - ‖w - z‖ ^ 2) + -φ w = -φ_ε w + -ε * ‖w - z‖ ^ 2 := by
          dsimp [φ_ε]; ring
        rw [hexp, Real.exp_add, mul_assoc]
      have hh_diff : Differentiable ℂ h :=
        hf.1.mul (((differentiable_id.const_mul _).sub_const _).cexp)
      have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, ‖f w‖ * Real.exp (-φ_ε w) ≤ B := by
        refine ⟨C₁ * (fockNorm φ_ε 2 f).toReal, by positivity, fun w ↦ ?_⟩
        have h1 := hpt1 φ_ε ν_ε (m - ε) hν_ε 2 (by norm_num) f hf w
        rwa [← ENNReal.ofReal_toReal hf.2.ne, ← ENNReal.ofReal_mul hC₁_pos.le,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      obtain ⟨B, hB_nn, hB_pt⟩ := hB
      have hh_mem : MemFock φ ∞ h := by
        refine ⟨hh_diff, ?_⟩
        simp only [fockNorm, ↓reduceIte]
        refine (iSup_le fun w ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
          (ENNReal.ofReal_lt_top (r := B))
        rw [h_norm w]
        have hexp1 : Real.exp (-ε * ‖w - z‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hε0, sq_nonneg ‖w - z‖])
        calc ‖f w‖ * Real.exp (-φ_ε w) * Real.exp (-ε * ‖w - z‖ ^ 2)
            ≤ B * 1 := mul_le_mul (hB_pt w) hexp1 (Real.exp_pos _).le hB_nn
          _ = B := mul_one B
      have hsumm_g : Summable (fun γ : ↥(⋃ i, Γs i) ↦ ‖g γ‖) := by
        have htop : (∑' γ : ↥(⋃ i, Γs i), ENNReal.ofReal ‖g γ‖) ≠ ⊤ :=
          (hg_sum.trans_lt ENNReal.coe_lt_top).ne
        simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal htop
      have hsumm_term : Summable (fun γ : ↥(⋃ i, Γs i) ↦ ‖g γ * h γ * (Real.exp (-φ γ) : ℂ)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_) (hsumm_g.mul_right B)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_assoc, h_norm γ]
        have hexp1 : Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hε0, sq_nonneg ‖(γ : ℂ) - z‖])
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (by positivity) hexp1 |>.trans (hB_pt γ)) (norm_nonneg _)
      have hfz_le : ‖f z‖ * Real.exp (-φ_ε z) ≤ ∑' γ : ↥(⋃ i, Γs i),
          ‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) * Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2)) := by
        have hz_eq : ‖f z‖ * Real.exp (-φ_ε z) = ‖h z * (Real.exp (-φ z) : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h_norm z]; simp
        rw [hz_eq, hg_rep h hh_mem]
        refine (norm_tsum_le_tsum_norm hsumm_term).trans_eq (tsum_congr fun γ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_assoc, h_norm γ]
      have hfz_enn : ENNReal.ofReal (‖f z‖ * Real.exp (-φ_ε z)) ≤ ∑' γ : ↥(⋃ i, Γs i),
          ENNReal.ofReal (‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) *
            Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2))) := by
        refine (ENNReal.ofReal_le_ofReal hfz_le).trans_eq (ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ by positivity) (hsumm_term.congr fun γ ↦ ?_))
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_assoc, h_norm γ]
      exact prop4_pointwise_cs C₀.coe_nonneg f g (by simpa using hg_sum) z hfz_enn
    have hnorm_sq : (fockNorm φ_ε 2 f) ^ 2 ≤ ENNReal.ofReal K_low ^ 2 *
        (seqNorm φ_ε 2 (⋃ i, Γs i) f) ^ 2 := by
      rw [fockNorm_two_sq_eq_boc hν_ε.subharmonic.continuous hf.1.continuous.aestronglyMeasurable,
        seqNorm_two_sq_eq_boc]
      have hfock_eq : BOC.fockNormSq (fun z ↦ 2 * φ_ε z) f =
          ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ_ε z)) := by
        refine lintegral_congr fun z ↦ ?_; rw [show -(2 * φ_ε z) = -2 * φ_ε z by ring]
      have hseq_eq : (∑' γ : ↥(⋃ i, Γs i), ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ))) =
          BOC.seqNormSq (fun z ↦ 2 * φ_ε z) (⋃ i, Γs i) f := by
        refine tsum_congr fun γ ↦ ?_; rw [show -2 * φ_ε γ = -(2 * φ_ε γ) by ring]
      have hconst_eq : ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ENNReal.ofReal (Real.pi / (2 * ε)) =
          ENNReal.ofReal K_low ^ 2 := by
        rw [← ENNReal.ofReal_pow hK_low_pos.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; dsimp [K_low]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc BOC.fockNormSq (fun z ↦ 2 * φ_ε z) f
          = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ_ε z)) := hfock_eq
        _ ≤ ∫⁻ z, ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ∑' γ : ↥(⋃ i, Γs i),
              ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
                Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := lintegral_mono hpt_z
        _ = ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ∫⁻ z, ∑' γ : ↥(⋃ i, Γs i),
              ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
                Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ∑' γ : ↥(⋃ i, Γs i), ∫⁻ z,
              ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
                Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by
            congr 1
            exact lintegral_tsum fun γ ↦ (ENNReal.continuous_ofReal.measurable.comp
              (by fun_prop)).aemeasurable
        _ = ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ∑' γ : ↥(⋃ i, Γs i),
              (ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ)) *
                ENNReal.ofReal (Real.pi / (2 * ε))) := by
            congr 1; refine tsum_congr fun γ ↦ ?_
            have heq : (fun z ↦ ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
                Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2))) =
                fun z ↦ ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ)) *
                  ENNReal.ofReal (Real.exp (-(2 * ε) * ‖z - (γ : ℂ)‖ ^ 2)) := by
              ext z
              rw [ENNReal.ofReal_mul (by positivity),
                show -2 * ε * ‖z - (γ : ℂ)‖ ^ 2 = -(2 * ε) * ‖z - (γ : ℂ)‖ ^ 2 by ring]
            rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_exp_neg_mul_normSq (2 * ε) (by positivity) γ]
        _ = (ENNReal.ofReal ((C₀ : ℝ) ^ 2) * ENNReal.ofReal (Real.pi / (2 * ε))) *
              BOC.seqNormSq (fun z ↦ 2 * φ_ε z) (⋃ i, Γs i) f := by
            rw [ENNReal.tsum_mul_right, mul_comm _ (ENNReal.ofReal (Real.pi / (2 * ε))),
              ← mul_assoc, hseq_eq]
        _ = ENNReal.ofReal K_low ^ 2 * BOC.seqNormSq (fun z ↦ 2 * φ_ε z) (⋃ i, Γs i) f := by
            rw [hconst_eq]
    have hpow := ENNReal.rpow_le_rpow hnorm_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
      ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    exact hpow
  let K_nn : ℝ≥0 := ⟨K_low, hK_low_pos.le⟩
  exact isSampling_two_of_pp_and_lower hPP fun f hf ↦ (hlow_bd f hf).trans_eq (by
    rw [show K_low = (K_nn : ℝ) from rfl, ENNReal.ofReal_coe_nnreal])

/-- **Proposition 4 (pp. 258–259, NOTEBOOK N-17):** If `Γ` is a finite union of uniformly separated
sequences and is sampling for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then for every `0 < ε < m`, `Γ` is sampling
for `𝓕^2_{φ - ε|z|²}`. -/
theorem prop4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ) (hS : IsSampling φ p Γ)
    {ε : ℝ} (hε0 : 0 < ε) (hεm : ε < m) :
    IsSampling (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 Γ := by
  by_cases hp_inf : p = ∞
  · subst hp_inf
    exact prop4_top hφ hfin hS hε0 hεm
  · set φ_ε : ℂ → ℝ := fun z ↦ φ z - ε * ‖z‖ ^ 2
    obtain ⟨ν_ε, hν_ε, _⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm
    obtain ⟨C_PP, hPP⟩ := plancherel_polya hν_ε hfin (p := 2) (by norm_num) (by norm_num)
    obtain ⟨Γ', hΓ'_sub, hsep', hS'⟩ := prop2 hφ hp hS
    have hΓ'_closed : IsClosed Γ' := BOC.IsSeparated.isClosed hsep'
    set ε₂ : ℝ := ε / 2
    have hε₂0 : 0 < ε₂ := half_pos hε0
    have hε₂m : ε₂ < m := by dsimp [ε₂]; linarith
    have hε₂m' : ε₂ < m - ε₂ := by dsimp [ε₂]; linarith
    set φ₂ : ℂ → ℝ := fun z ↦ φ z - ε₂ * ‖z‖ ^ 2
    obtain ⟨ν₂, hν₂, hμ_split⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε₂0.le hε₂m
    have hS'_top : IsSampling φ₂ ∞ Γ' := by
      rw [theorem3 hν₂ hΓ'_closed]
      rintro ⟨Λ, ψ⟩ ⟨hΛ_closed, a, hΓ'_conv, hφ₂_conv⟩ f hf hvanish
      obtain ⟨ν_ψ, hν_ψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hν₂ hφ₂_conv
      set ψ_tilde : ℂ → ℝ := fun z ↦ ψ z + ε₂ * ‖z‖ ^ 2
      have hφ_conv : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ_tilde atTop := by
        rw [tendstoLocallyUniformly_iff_forall_isCompact] at hφ₂_conv ⊢
        intro K hK
        have hu := Metric.tendstoUniformlyOn_iff.mp (hφ₂_conv K hK)
        rw [Metric.tendstoUniformlyOn_iff]
        intro δ hδ
        filter_upwards [hu δ hδ] with j hj z hz
        have htrans : phiTrans μ (a j) z = phiTrans ν₂ (a j) z + ε₂ * ‖z‖ ^ 2 := by
          rw [hμ_split]
          exact phiTrans_add_quadratic hν₂ hε₂0.le (a j) z
        simpa [ψ_tilde, htrans, Real.dist_eq] using hj z hz
      have hW_tilde : (Λ, ψ_tilde) ∈ WeakLimitSet μ Γ' :=
        ⟨hΛ_closed, a, hΓ'_conv, hφ_conv⟩
      have hS_Λ := lemma3 hφ hp hsep' hS' hW_tilde
      have hf_mem : MemFock ψ_tilde p f := by
        refine ⟨hf.1, ?_⟩
        simp only [fockNorm, hp_inf, ↓reduceIte]
        have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_inf
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
        have hψ_tilde_cont : Continuous ψ_tilde :=
          hν_ψ.subharmonic.continuous.add (continuous_const.mul (continuous_norm.pow 2))
        have hg_meas : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-ψ_tilde z) : ℂ)) volume :=
          (hf.1.continuous.mul
            (Complex.continuous_ofReal.comp hψ_tilde_cont.neg.rexp)).aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hg_meas]
        set B : ℝ := (fockNorm ψ ∞ f).toReal
        have hB : ∀ z : ℂ, ‖f z‖ * Real.exp (-ψ z) ≤ B := fun z ↦ by
          have hle : ENNReal.ofReal (‖f z‖ * Real.exp (-ψ z)) ≤ fockNorm ψ ∞ f := by
            simp only [fockNorm, ↓reduceIte]
            exact le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-ψ w))) z
          have h1 := ENNReal.toReal_mono hf.2.ne hle
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1
        have hlint : ∫⁻ z, ‖f z * (Real.exp (-ψ_tilde z) : ℂ)‖ₑ ^ p.toReal ≤
            ENNReal.ofReal (B ^ p.toReal) * ENNReal.ofReal (Real.pi / (p.toReal * ε₂)) := by
          calc ∫⁻ z, ‖f z * (Real.exp (-ψ_tilde z) : ℂ)‖ₑ ^ p.toReal
              ≤ ∫⁻ z : ℂ, ENNReal.ofReal (B ^ p.toReal) *
                  ENNReal.ofReal (Real.exp (-(p.toReal * ε₂) * ‖z - (0 : ℂ)‖ ^ 2)) := by
                refine lintegral_mono fun z ↦ ?_
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
                  ← ENNReal.ofReal_mul (by positivity)]
                apply ENNReal.ofReal_le_ofReal
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
                  Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, sub_zero]
                have hexp : Real.exp (-(p.toReal * ε₂) * ‖z‖ ^ 2) =
                    Real.exp (-ε₂ * ‖z‖ ^ 2 * p.toReal) := by congr 1; ring
                have hexp2 : Real.exp (-ψ_tilde z * p.toReal) =
                    Real.exp (-ψ z * p.toReal) * Real.exp (-ε₂ * ‖z‖ ^ 2 * p.toReal) := by
                  rw [← Real.exp_add]; congr 1; dsimp [ψ_tilde]; ring
                rw [hexp, hexp2, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                rw [Real.exp_mul, ← Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le]
                exact Real.rpow_le_rpow (by positivity) (hB z) hq.le
            _ = ENNReal.ofReal (B ^ p.toReal) *
                  ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-(p.toReal * ε₂) * ‖z - (0 : ℂ)‖ ^ 2)) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            _ = ENNReal.ofReal (B ^ p.toReal) * ENNReal.ofReal (Real.pi / (p.toReal * ε₂)) := by
                rw [lintegral_exp_neg_mul_normSq (p.toReal * ε₂) (mul_pos hq hε₂0) 0]
        exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq.le)
          (hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
      obtain ⟨C_Λ, _, hC_Λ⟩ := hS_Λ
      have hseq0 : seqNorm ψ_tilde p Λ f = 0 := by
        simp only [seqNorm, hp_inf, ↓reduceIte]
        have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_inf
        have h0 : (∑' l : Λ, ENNReal.ofReal (‖f l‖ * Real.exp (-ψ_tilde l)) ^ p.toReal) = 0 := by
          trans (∑' _ : Λ, (0 : ℝ≥0∞))
          · congr 1; ext l; simp [hvanish l.1 l.2, ENNReal.zero_rpow_of_pos hq]
          · exact tsum_zero
        rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq)]
      have hf0 : fockNorm ψ_tilde p f = 0 := by
        have hle := (hC_Λ f hf_mem).2
        rw [hseq0, mul_zero] at hle
        exact le_antisymm hle zero_le
      obtain ⟨ν_tilde, hν_tilde⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hφ hφ_conv
      obtain ⟨C_pt, _, hpt⟩ := lemma1_pointwise M (hφ.hm.trans_le hφ.hmM)
      ext z
      have hz := hpt ψ_tilde ν_tilde m hν_tilde p hp f hf_mem z
      rw [hf0, mul_zero] at hz
      have hle0 : ‖f z‖ * Real.exp (-ψ_tilde z) ≤ 0 :=
        ENNReal.ofReal_eq_zero.1 (le_antisymm hz bot_le)
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left hle0 (Real.exp_pos _))
    have hfin' : IsFiniteUnionSeparated Γ' := ⟨1, fun _ ↦ Γ', fun _ ↦ hsep', (iUnion_const _).symm⟩
    have hS'_2 : IsSampling (fun z ↦ φ₂ z - ε₂ * ‖z‖ ^ 2) 2 Γ' :=
      prop4_top hν₂ hfin' hS'_top hε₂0 hε₂m'
    have hφ_eq : (fun z ↦ φ₂ z - ε₂ * ‖z‖ ^ 2) = φ_ε := by
      ext z; dsimp [φ₂, φ_ε, ε₂]; ring
    rw [hφ_eq] at hS'_2
    obtain ⟨K', _, hK'⟩ := hS'_2
    refine isSampling_two_of_pp_and_lower (K := K') hPP fun f hf ↦ (hK' f hf).2.trans ?_
    gcongr
    simp only [seqNorm, show (2 : ℝ≥0∞) ≠ ∞ by norm_num, ↓reduceIte]
    exact ENNReal.rpow_le_rpow (tsum_mono_subtype (fun γ ↦
      ENNReal.ofReal (‖f γ‖ * Real.exp (-φ_ε γ)) ^ (2 : ℝ≥0∞).toReal) hΓ'_sub) (by positivity)

/-! ### Section 5: Corollary 2 -/

/-- **Corollary 2 (p. 259):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`), then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ) :
    criticalDensity ≤ lowerDensity μ Γ := by
  have hfin : IsFiniteUnionSeparated Γ := ⟨1, fun _ ↦ Γ, fun _ ↦ hsep, (iUnion_const _).symm⟩
  have hstep : ∀ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) * criticalDensity ≤
      lowerDensity μ Γ := fun n ↦ by
    set ε : ℝ := m / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by have := hφ.hm; positivity
    have hεm : ε < m := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hφ.hm, Nat.cast_nonneg (α := ℝ) n]
    have hS_ε := prop4 hφ hp hfin hS hε0 hεm
    obtain ⟨ν_ε, hν_ε, hμ_eq⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm
    have hcrit_le := corollary1_sampling hν_ε hsep hS_ε
    have hdens_le := lowerDensity_le_mul_add_quadratic hν_ε hε0.le Γ
    rw [← hμ_eq] at hdens_le
    have h1_eq : 1 + ε / (m - ε) = m / (m - ε) := by
      have hmε : m - ε ≠ 0 := (sub_pos.2 hεm).ne'
      field_simp; ring
    have hinv : ENNReal.ofReal ((m - ε) / m) * ENNReal.ofReal (m / (m - ε)) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg (sub_pos.2 hεm).le hφ.hm.le)]
      have hmε : m - ε ≠ 0 := (sub_pos.2 hεm).ne'
      have hm0 : m ≠ 0 := hφ.hm.ne'
      have : (m - ε) / m * (m / (m - ε)) = 1 := by field_simp
      rw [this, ENNReal.ofReal_one]
    have hfrac : (m - ε) / m = 1 - 1 / ((n : ℝ) + 2) := by
      dsimp [ε]; field_simp [hφ.hm.ne']
    rw [← hfrac]
    calc ENNReal.ofReal ((m - ε) / m) * criticalDensity
        ≤ ENNReal.ofReal ((m - ε) / m) * lowerDensity ν_ε Γ := by gcongr
      _ ≤ ENNReal.ofReal ((m - ε) / m) *
            (ENNReal.ofReal (m / (m - ε)) * lowerDensity μ Γ) := by
          gcongr; rwa [h1_eq] at hdens_le
      _ = (ENNReal.ofReal ((m - ε) / m) * ENNReal.ofReal (m / (m - ε))) * lowerDensity μ Γ := by
          ring
      _ = lowerDensity μ Γ := by rw [hinv, one_mul]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) * criticalDensity)
      atTop (𝓝 criticalDensity) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
      simpa [ENNReal.ofReal_one, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa using ENNReal.Tendsto.mul h2 (Or.inl one_ne_zero) tendsto_const_nhds
      (Or.inr ENNReal.one_ne_top)
  exact le_of_tendsto' hlim hstep

end BD
