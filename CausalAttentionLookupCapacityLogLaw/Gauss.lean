/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Gaussian integrals

Integrals of `exp (-b ‖x‖² + ⟨w, x⟩ + c)` over `ℝ^d`, for `b > 0`.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ}

theorem gauss_ofReal (b : ℝ) (w x : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + (1 : ℂ) * (inner ℝ w x : ℝ))
      = ((Real.exp (-b * ‖x‖ ^ 2 + inner ℝ w x) : ℝ) : ℂ) := by
  push_cast
  ring_nf

theorem integrable_gauss {b : ℝ} (hb : 0 < b) (w : EuclideanSpace ℝ (Fin d)) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖x‖ ^ 2 + inner ℝ w x) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    (b := (b : ℂ)) (by simpa using hb) 1 w
  simp_rw [gauss_ofReal] at h
  exact h.re.congr (Filter.Eventually.of_forall fun x => Complex.ofReal_re _)

theorem integral_gauss {b : ℝ} (hb : 0 < b) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖x‖ ^ 2 + inner ℝ w x)
      = (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (‖w‖ ^ 2 / (4 * b)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    (b := (b : ℂ)) (by simpa using hb) 1 w
  simp_rw [gauss_ofReal] at h
  rw [integral_complex_ofReal] at h
  have h2 : (0 : ℝ) ≤ Real.pi / b := by positivity
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  rw [Complex.ofReal_cpow h2]
  simp

theorem integrable_gauss_add {b : ℝ} (hb : 0 < b) (w : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖x‖ ^ 2 + inner ℝ w x + c) := by
  simp_rw [Real.exp_add _ c]
  exact (integrable_gauss hb w).mul_const _

theorem integral_gauss_add {b : ℝ} (hb : 0 < b) (w : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖x‖ ^ 2 + inner ℝ w x + c)
      = (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (‖w‖ ^ 2 / (4 * b) + c) := by
  simp_rw [Real.exp_add _ c]
  rw [integral_mul_const, integral_gauss hb w, mul_assoc]

/-! ## Products of two Gaussian bumps -/

theorem two_bumps_eq (b₁ b₂ : ℝ) (a₁ a₂ w z : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-b₁ * ‖z - a₁‖ ^ 2) * Real.exp (-b₂ * ‖z - a₂‖ ^ 2) * Real.exp (inner ℝ w z)
      = Real.exp (-(b₁ + b₂) * ‖z‖ ^ 2 + inner ℝ ((2 * b₁) • a₁ + (2 * b₂) • a₂ + w) z
        + (-b₁ * ‖a₁‖ ^ 2 - b₂ * ‖a₂‖ ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real, norm_sub_sq_real, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm a₁ z, real_inner_comm a₂ z]
  ring_nf

theorem integrable_two_bumps {b₁ b₂ : ℝ} (hb : 0 < b₁ + b₂) (a₁ a₂ w : EuclideanSpace ℝ (Fin d)) :
    Integrable fun z => Real.exp (-b₁ * ‖z - a₁‖ ^ 2) * Real.exp (-b₂ * ‖z - a₂‖ ^ 2) * Real.exp (inner ℝ w z) := by
  simp_rw [two_bumps_eq]
  exact integrable_gauss_add hb _ _

theorem integral_two_bumps {b₁ b₂ : ℝ} (hb : 0 < b₁ + b₂) (a₁ a₂ w : EuclideanSpace ℝ (Fin d)) :
    ∫ z, Real.exp (-b₁ * ‖z - a₁‖ ^ 2) * Real.exp (-b₂ * ‖z - a₂‖ ^ 2) * Real.exp (inner ℝ w z)
      = (Real.pi / (b₁ + b₂)) ^ ((d : ℝ) / 2) *
        Real.exp (‖(2 * b₁) • a₁ + (2 * b₂) • a₂ + w‖ ^ 2 / (4 * (b₁ + b₂))
          + (-b₁ * ‖a₁‖ ^ 2 - b₂ * ‖a₂‖ ^ 2)) := by
  simp_rw [two_bumps_eq]
  exact integral_gauss_add hb _ _

end CausalAttentionLookupCapacityLogLaw
