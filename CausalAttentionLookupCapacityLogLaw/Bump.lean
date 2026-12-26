/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.SphereMoments
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Step 0 of the written proof: Gaussian bumps

For `β > 0` the function `bump β x` is a Gaussian bump around `x`, normalised so that the integral of
`bump β x * bump β y` over `ℝ^d` is the kernel `e^{-(β/2)|x - y|²}`. The file also computes the integral of
`bump β x * bump β y` against the squared distance to a point, which Lemma 2 of the written proof needs.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ} {β : ℝ}

/-- The function `z ↦ (2β/π)^{d/4} e^{-β|z - x|²}`, for `β > 0`. In the notation of the written proof it is
`√c₀ h(x, z)`. -/
noncomputable def bump (β : ℝ) (x z : Vec d) : ℝ :=
  (2 * β / Real.pi) ^ ((d : ℝ) / 4) * Real.exp (-β * ‖z - x‖ ^ 2)

/-- The midpoint `(x + y)/2`. -/
noncomputable def mid (x y : Vec d) : Vec d := (1 / 2 : ℝ) • (x + y)

theorem bump_pos (hβ : 0 < β) (x z : Vec d) : 0 < bump β x z := by
  have := Real.pi_pos
  unfold bump
  positivity

theorem bump_le (hβ : 0 < β) (x z : Vec d) : bump β x z ≤ (2 * β / Real.pi) ^ ((d : ℝ) / 4) := by
  have := Real.pi_pos
  unfold bump
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  nlinarith [sq_nonneg ‖z - x‖]

theorem continuous_bump : Continuous fun p : Vec d × Vec d => bump β p.1 p.2 := by
  unfold bump
  fun_prop

theorem continuous_bump_left (z : Vec d) : Continuous fun x : Vec d => bump β x z := by
  unfold bump
  fun_prop

theorem continuous_bump_right (x : Vec d) : Continuous fun z : Vec d => bump β x z := by
  unfold bump
  fun_prop

theorem gaussKernel_pos (x y : Vec d) : 0 < gaussKernel β x y := Real.exp_pos _

theorem gaussKernel_le_one (hβ : 0 < β) (x y : Vec d) : gaussKernel β x y ≤ 1 := by
  refine Real.exp_le_one_iff.2 ?_
  nlinarith [sq_nonneg ‖x - y‖]

theorem gaussKernel_comm (x y : Vec d) : gaussKernel β x y = gaussKernel β y x := by
  rw [gaussKernel, gaussKernel, norm_sub_rev]

theorem continuous_gaussKernel : Continuous fun p : Vec d × Vec d => gaussKernel β p.1 p.2 := by
  unfold gaussKernel
  fun_prop

theorem continuous_gaussKernel_left (y : Vec d) : Continuous fun x : Vec d => gaussKernel β x y := by
  unfold gaussKernel
  fun_prop

theorem continuous_gaussKernel_right (x : Vec d) : Continuous fun y : Vec d => gaussKernel β x y := by
  unfold gaussKernel
  fun_prop

theorem norm_sq_sub_add (x y z : Vec d) :
    ‖z - x‖ ^ 2 + ‖z - y‖ ^ 2 = 2 * ‖z - mid x y‖ ^ 2 + ‖x - y‖ ^ 2 / 2 := by
  have h := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have h1 : z - x + (z - y) = (2 : ℝ) • (z - mid x y) := by
    rw [mid, smul_sub, smul_smul]
    norm_num
    rw [two_smul]
    abel
  have h2 : z - x - (z - y) = -(x - y) := by abel
  rw [h1, h2, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  nlinarith

/-- Identity (0.2) of the written proof, without square roots. -/
theorem bump_mul_bump (x y z : Vec d) : bump β x z * bump β y z = gaussKernel β x y * bump β (mid x y) z ^ 2 := by
  have h := norm_sq_sub_add x y z
  have h1 : -β * ‖z - x‖ ^ 2 + -β * ‖z - y‖ ^ 2 = -(β / 2) * ‖x - y‖ ^ 2 + (-β * ‖z - mid x y‖ ^ 2 + -β * ‖z - mid x y‖ ^ 2) := by
    linear_combination (-β) * h
  unfold bump gaussKernel
  rw [mul_mul_mul_comm, ← Real.exp_add, h1, Real.exp_add, Real.exp_add]
  ring

/-- The scaling between the weight `e^{-2β|u|²}` and the weight of `gaussW`. -/
theorem integral_scale (β : ℝ) (f : Vec d → ℝ) :
    ∫ u : Vec d, Real.exp (-(1 / 2) * ‖(2 * √β) • u‖ ^ 2) * f ((2 * √β) • u)
      = |((2 * √β) ^ d)⁻¹| * ∫ x, f x ∂gaussW d := by
  have h := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun x => Real.exp (-(1 / 2) * ‖x‖ ^ 2) * f x) (2 * √β)
  rw [integral_gaussW]
  simpa using h

theorem exp_scale (hβ : 0 < β) (u : Vec d) :
    Real.exp (-(1 / 2) * ‖(2 * √β) • u‖ ^ 2) = Real.exp (-β * ‖u‖ ^ 2) ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.exp_nat_mul, mul_pow, mul_pow, Real.sq_sqrt hβ.le]
  push_cast
  ring_nf

theorem integrable_scale (hβ : 0 < β) {f : Vec d → ℝ}
    (h : Integrable fun x : Vec d => Real.exp (-(1 / 2) * ‖x‖ ^ 2) * f x) :
    Integrable fun u : Vec d => Real.exp (-β * ‖u‖ ^ 2) ^ 2 * f ((2 * √β) • u) := by
  have h1 := h.comp_smul (R := (2 * √β)) (by positivity)
  simpa only [exp_scale hβ] using h1

theorem integrable_exp_mul_pow (q : ℕ) :
    Integrable fun x : Vec d => Real.exp (-(1 / 2) * ‖x‖ ^ 2) * ‖x‖ ^ (2 * q) := by
  have h := integrable_norm_pow (d := d) q
  rw [gaussW, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

theorem bump_const_sq (hβ : 0 < β) :
    ((2 * β / Real.pi) ^ ((d : ℝ) / 4)) ^ 2 * (Real.pi / (2 * β)) ^ ((d : ℝ) / 2) = 1 := by
  have := Real.pi_pos
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (d : ℝ) / 4 * (2 : ℕ) = d / 2 by push_cast; ring,
    ← Real.mul_rpow (by positivity) (by positivity)]
  have h : 2 * β / Real.pi * (Real.pi / (2 * β)) = 1 := by field_simp
  rw [h, Real.one_rpow]

theorem bump_zero_sq (z : Vec d) :
    bump β 0 z ^ 2 = ((2 * β / Real.pi) ^ ((d : ℝ) / 4)) ^ 2 * Real.exp (-β * ‖z‖ ^ 2) ^ 2 := by
  rw [bump, sub_zero, mul_pow]

theorem integral_bump_zero_sq (hβ : 0 < β) :
    Integrable (fun z : Vec d => bump β 0 z ^ 2) ∧ ∫ z : Vec d, bump β 0 z ^ 2 = 1 := by
  have h1 : ∀ z : Vec d, Real.exp (-β * ‖z‖ ^ 2) ^ 2 = Real.exp (-(2 * β) * ‖z‖ ^ 2 + inner ℝ (0 : Vec d) z) := fun z => by
    rw [← Real.exp_nat_mul, inner_zero_left]
    push_cast
    ring_nf
  simp only [bump_zero_sq, h1]
  refine ⟨(integrable_gauss (by positivity) 0).const_mul _, ?_⟩
  rw [integral_const_mul, integral_gauss (by positivity), norm_zero]
  simpa using bump_const_sq (d := d) hβ

theorem integral_bump_zero_sq_mul_norm (hβ : 0 < β) :
    Integrable (fun z : Vec d => bump β 0 z ^ 2 * ‖z‖ ^ 2) ∧
      ∫ z : Vec d, bump β 0 z ^ 2 * ‖z‖ ^ 2 = d / (4 * β) := by
  have h4 : ∀ z : Vec d, ‖z‖ ^ 2 = 1 / (4 * β) * ‖(2 * √β) • z‖ ^ 2 := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, Real.sq_sqrt hβ.le]
    field_simp
    norm_num
  have hi : Integrable fun z : Vec d => Real.exp (-β * ‖z‖ ^ 2) ^ 2 * ‖(2 * √β) • z‖ ^ 2 :=
    integrable_scale hβ (f := fun x => ‖x‖ ^ 2) (by simpa using integrable_exp_mul_pow (d := d) 1)
  have h5 : ∀ z : Vec d, bump β 0 z ^ 2 * ‖z‖ ^ 2 = ((2 * β / Real.pi) ^ ((d : ℝ) / 4)) ^ 2 * (1 / (4 * β)) *
      (Real.exp (-β * ‖z‖ ^ 2) ^ 2 * ‖(2 * √β) • z‖ ^ 2) := fun z => by
    rw [bump_zero_sq]
    linear_combination (((2 * β / Real.pi) ^ ((d : ℝ) / 4)) ^ 2 * Real.exp (-β * ‖z‖ ^ 2) ^ 2) * h4 z
  simp only [h5]
  refine ⟨hi.const_mul _, ?_⟩
  have h6 := integral_scale (d := d) β fun x => ‖x‖ ^ 2
  have h7 := integral_scale (d := d) β fun _ => 1
  have h8 := (integral_bump_zero_sq (d := d) hβ).2
  have h9 := norm_moment_succ (d := d) 0
  simp only [exp_scale hβ, mul_one] at h6 h7
  simp only [bump_zero_sq, integral_const_mul] at h8
  simp only [zero_add, mul_one, mul_zero, Nat.cast_zero, add_zero, pow_zero] at h9
  rw [integral_const_mul, h6, h9]
  rw [h7] at h8
  linear_combination (d / (4 * β) : ℝ) * h8

theorem bump_sq_translate (m z : Vec d) : bump β m z ^ 2 = bump β 0 (z - m) ^ 2 := by
  simp [bump]

theorem integral_bump_sq (hβ : 0 < β) (m : Vec d) :
    Integrable (fun z => bump β m z ^ 2) ∧ ∫ z, bump β m z ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := integral_bump_zero_sq (d := d) hβ
  simp only [bump_sq_translate m]
  exact ⟨h1.comp_sub_right m, by rw [integral_sub_right_eq_self (fun z => bump β 0 z ^ 2) m, h2]⟩

theorem integral_bump_sq_mul_dist (hβ : 0 < β) (m k : Vec d) :
    Integrable (fun z => bump β m z ^ 2 * ‖z - k‖ ^ 2) ∧
      ∫ z, bump β m z ^ 2 * ‖z - k‖ ^ 2 = ‖m - k‖ ^ 2 + d / (4 * β) := by
  obtain ⟨h1, h2⟩ := integral_bump_zero_sq (d := d) hβ
  obtain ⟨h3, h4⟩ := integral_bump_zero_sq_mul_norm (d := d) hβ
  set a := m - k with ha
  have h5 : Integrable fun z : Vec d => bump β 0 z ^ 2 * inner ℝ z a := by
    refine (h3.add (h1.mul_const (‖a‖ ^ 2))).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact Continuous.aestronglyMeasurable
        (((continuous_bump_right 0).pow 2).mul (by fun_prop))
    · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := abs_real_inner_le_norm z a
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (‖z‖ - ‖a‖), sq_nonneg ‖z‖, sq_nonneg ‖a‖]
  have h6 : ∫ z : Vec d, bump β 0 z ^ 2 * inner ℝ z a = 0 := by
    have h := integral_neg_eq_self (fun z : Vec d => bump β 0 z ^ 2 * inner ℝ z a) volume
    have h7 : ∀ z : Vec d, bump β 0 (-z) = bump β 0 z := fun z => by simp [bump]
    simp only [h7, inner_neg_left, mul_neg, integral_neg] at h
    linarith
  have h7 : ∀ z : Vec d, bump β m z ^ 2 * ‖z - k‖ ^ 2 = bump β 0 (z - m) ^ 2 * ‖(z - m) + a‖ ^ 2 := fun z => by
    rw [bump_sq_translate, ha, sub_add_sub_cancel]
  have h8 : ∀ z : Vec d, bump β 0 z ^ 2 * ‖z + a‖ ^ 2
      = bump β 0 z ^ 2 * ‖z‖ ^ 2 + 2 * (bump β 0 z ^ 2 * inner ℝ z a) + ‖a‖ ^ 2 * bump β 0 z ^ 2 := fun z => by
    rw [norm_add_sq_real]
    ring
  have i1 : Integrable fun z : Vec d => bump β 0 z ^ 2 * ‖z‖ ^ 2 + 2 * (bump β 0 z ^ 2 * inner ℝ z a) :=
    h3.add (h5.const_mul 2)
  have i2 : Integrable fun z : Vec d => ‖a‖ ^ 2 * bump β 0 z ^ 2 := h1.const_mul _
  simp only [h7]
  constructor
  · refine Integrable.comp_sub_right (f := fun z : Vec d => bump β 0 z ^ 2 * ‖z + a‖ ^ 2) ?_ m
    simp only [h8]
    exact i1.add i2
  · rw [integral_sub_right_eq_self (fun z : Vec d => bump β 0 z ^ 2 * ‖z + a‖ ^ 2) m]
    simp only [h8]
    rw [integral_add i1 i2, integral_add h3 (h5.const_mul 2), integral_const_mul, integral_const_mul, h4, h6, h2]
    ring

/-- Identity (0.1) of the written proof. -/
theorem integral_bump_mul_bump (hβ : 0 < β) (x y : Vec d) :
    Integrable (fun z => bump β x z * bump β y z) ∧ ∫ z, bump β x z * bump β y z = gaussKernel β x y := by
  obtain ⟨h1, h2⟩ := integral_bump_sq hβ (mid x y)
  simp only [bump_mul_bump]
  exact ⟨h1.const_mul _, by rw [integral_const_mul, h2, mul_one]⟩

theorem integral_bump_mul_bump_mul_dist (hβ : 0 < β) (x y k : Vec d) :
    Integrable (fun z => bump β x z * bump β y z * ‖z - k‖ ^ 2) ∧
      ∫ z, bump β x z * bump β y z * ‖z - k‖ ^ 2
        = gaussKernel β x y * (‖mid x y - k‖ ^ 2 + d / (4 * β)) := by
  obtain ⟨h1, h2⟩ := integral_bump_sq_mul_dist hβ (mid x y) k
  simp only [bump_mul_bump, mul_assoc (gaussKernel β x y)]
  exact ⟨h1.const_mul _, by rw [integral_const_mul, h2]⟩

end CausalAttentionLookupCapacityLogLaw
