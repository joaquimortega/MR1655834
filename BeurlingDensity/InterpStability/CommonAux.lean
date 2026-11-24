import BeurlingDensity.Defs

/-!
# Interpolation stability: common weighted-space helpers

Basic facts about `fockNorm`, `seqNorm` and `interpConst` used throughout the proofs of
Lemmas 5, 6, 7 (`InterpStability.lean`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- If `interpConst φ p Γ < M₀`, every `a` of finite `ℓ^p`-norm on `Γ` has an interpolant
in `𝓕^p_φ` of norm at most `M₀ ‖a‖`. -/
lemma mem_interpConst_set_of_lt {φ : ℂ → ℝ} {p : ℝ≥0∞} {Γ : Set ℂ} {M₀ : ℝ≥0∞}
    (h : interpConst φ p Γ < M₀) (a : ℂ → ℂ) (ha : seqNorm φ p Γ a < ∞) :
    ∃ f : ℂ → ℂ, MemFock φ p f ∧ (∀ γ ∈ Γ, f γ = a γ) ∧ fockNorm φ p f ≤ M₀ * seqNorm φ p Γ a := by
  unfold interpConst at h
  obtain ⟨M₁, hM₁, hM₁_lt⟩ := sInf_lt_iff.mp h
  obtain ⟨f, hf, hfa, hfn⟩ := hM₁ a ha
  exact ⟨f, hf, hfa, hfn.trans (mul_le_mul_of_nonneg_right hM₁_lt.le zero_le)⟩

/-- Triangle inequality for `fockNorm` (`1 ≤ p`). -/
lemma fockNorm_add_le (φ : ℂ → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ℂ → ℂ) :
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

/-- Homogeneity of `fockNorm` under complex scalars. -/
lemma fockNorm_smul (φ : ℂ → ℝ) (p : ℝ≥0∞) (c : ℂ) (f : ℂ → ℂ) :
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

/-- A single weighted sample is bounded by the sequence norm. -/
lemma seqNorm_apply_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ : Set ℂ}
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

/-- The sequence norm is monotone in the index set. -/
lemma seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ' Γ : Set ℂ}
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

end BD
