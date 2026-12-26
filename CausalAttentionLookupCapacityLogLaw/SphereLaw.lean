/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Basic
public import CausalAttentionLookupCapacityLogLaw.SphereExp

/-!
# The uniform measure as the law of a random direction

For `d ≥ 1` the uniform probability measure on the sphere of `ℝ^d` is the law of `x / ‖x‖` under the Gaussian weight.
So averages of functions of `⟨x, y⟩` over the uniform unit vector `y` do not depend on the unit vector `x`. This file
also has the power series of `Φ_d`, for `d ≥ 1`.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ}

/-- Polar coordinates for the Gaussian weight, up to a constant that does not depend on `f`. -/
theorem exists_polar (hd : 1 ≤ d) (e : Vec d) : ∃ c : ℝ, ∀ f : Vec d → ℝ,
    ∫ x, f (dir e x) ∂gaussW d
      = (∫ y : Metric.sphere (0 : Vec d) 1, f y ∂(volume : Measure (Vec d)).toSphere) * c := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨∫ r : Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * (r : ℝ) ^ 2)
    ∂Measure.volumeIoiPow (Module.finrank ℝ (Vec d) - 1), fun f => ?_⟩
  rw [integral_gaussW, ← integral_prod_mul,
    ← (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Vec d))).integral_comp
      (Homeomorph.measurableEmbedding _)]
  have h1 : ∫ x : Vec d, Real.exp (-(1 / 2) * ‖x‖ ^ 2) * f (dir e x)
      = ∫ x in ({0}ᶜ : Set (Vec d)), Real.exp (-(1 / 2) * ‖x‖ ^ 2) * f (dir e x) := by
    rw [restrict_compl_singleton]
  rw [h1, ← integral_subtype_comap (measurableSet_singleton _).compl
    (fun x : Vec d => Real.exp (-(1 / 2) * ‖x‖ ^ 2) * f (dir e x))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : (x : Vec d) ≠ 0 := x.2
  simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
  rw [dir, ite_eq_right hx]
  ring

theorem integral_uniform_eq (hd : 1 ≤ d) (e : Vec d) (f : Vec d → ℝ) :
    ∫ y : Metric.sphere (0 : Vec d) 1, f y ∂uniformSphere d = (gaussMass d)⁻¹ * ∫ x, f (dir e x) ∂gaussW d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨c, hc⟩ := exists_polar hd e
  have h1 := hc fun _ => 1
  rw [← gaussMass] at h1
  have h2 := gaussMass_pos (d := d)
  rw [hc f, h1, uniformSphere, integral_smul_measure]
  rw [h1] at h2
  simp only [integral_const, smul_eq_mul, mul_one, ENNReal.toReal_inv] at h2 ⊢
  change 0 < (volume : Measure (Vec d)).toSphere.real Set.univ * c at h2
  change ((volume : Measure (Vec d)).toSphere.real Set.univ)⁻¹ * _ = _
  have h3 : (volume : Measure (Vec d)).toSphere.real Set.univ ≠ 0 := left_ne_zero_of_mul h2.ne'
  have h4 : c ≠ 0 := right_ne_zero_of_mul h2.ne'
  field_simp

/-- Rotation invariance of the uniform measure, in the only form that is used. -/
theorem integral_uniform_inner (hd : 1 ≤ d) (f : ℝ → ℝ) {v w : Vec d} (h : ‖v‖ = ‖w‖) :
    ∫ y : Metric.sphere (0 : Vec d) 1, f (inner ℝ v (y : Vec d)) ∂uniformSphere d
      = ∫ y : Metric.sphere (0 : Vec d) 1, f (inner ℝ w (y : Vec d)) ∂uniformSphere d := by
  rw [integral_uniform_eq hd 0 fun y => f (inner ℝ v y), integral_uniform_eq hd 0 fun y => f (inner ℝ w y),
    integral_dir_eq hd 0 h f]

theorem sphereMean_eq_Phi (hd : 1 ≤ d) (β : ℝ) {x : Vec d} (hx : ‖x‖ = 1) : sphereMean β x = Phi d β := by
  have := isProbabilityMeasure_uniformSphere hd
  have h : ∀ x' : Metric.sphere (0 : Vec d) 1, sphereMean β (x' : Vec d) = sphereMean β x := fun x' =>
    integral_uniform_inner hd (fun s => Real.exp (β * s)) (v := (x' : Vec d)) (w := x) (by simp [hx])
  rw [Phi, integral_congr_ae (Filter.Eventually.of_forall h)]
  simp

theorem Phi_pos (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) : 0 < Phi d β := (Real.exp_pos _).trans_le (Phi_mem hd hβ).1

theorem capacityConst_pos (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) : 0 < capacityConst d β :=
  div_pos (Real.exp_pos _) (Phi_pos hd hβ)

/-- The first moment of the uniform measure, used for the first key in the bound for the sphere. -/
theorem integral_uniform_inner_self (hd : 1 ≤ d) (w : Vec d) :
    ∫ y : Metric.sphere (0 : Vec d) 1, inner ℝ w (y : Vec d) ∂uniformSphere d = 0 := by
  have h := integral_uniform_inner hd (fun s => s) (v := w) (w := -w) (by simp)
  simp only [inner_neg_left, integral_neg] at h
  linarith

/-! ## The power series of `Φ_d` -/

theorem dirMoment_even (hd : 1 ≤ d) {e v : Vec d} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (m : ℕ) :
    dirMoment e v (2 * m) / ((2 * m).factorial : ℝ)
      = gaussMass d * (1 / (m.factorial : ℝ) * (1 / (2 * d)) ^ m * ∏ j ∈ Finset.range m, 1 / (1 + 2 * (j : ℝ) / d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  induction m with
  | zero => simp [dirMoment, gaussMass]
  | succ m ih =>
    have h := dirMoment_recursion hd he hv (2 * m)
    have h1 : dirMoment e v (2 * (m + 1)) = (2 * m + 1) / (d + 2 * m) * dirMoment e v (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, div_mul_eq_mul_div, eq_div_iff (by positivity)]
      push_cast at h
      linear_combination h
    have h2 : ((2 * (m + 1)).factorial : ℝ) = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have h3 : dirMoment e v (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)
        = 1 / ((d + 2 * m) * (2 * m + 2)) * (dirMoment e v (2 * m) / ((2 * m).factorial : ℝ)) := by
      rw [h1, h2]
      field_simp
    rw [h3, ih, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

theorem hasSum_Phi (hd : 1 ≤ d) (t : ℝ) :
    HasSum (fun m : ℕ => 1 / (m.factorial : ℝ) * (t ^ 2 / (2 * d)) ^ m * ∏ j ∈ Finset.range m, 1 / (1 + 2 * (j : ℝ) / d))
      (Phi d t) := by
  obtain ⟨x, hx⟩ := exists_unit hd
  have h := (hasSum_dirExp hx hx 0 t).mul_left (gaussMass d)⁻¹
  have h0 : (gaussMass d)⁻¹ * dirExp x x 0 t = Phi d t := by
    rw [← sphereMean_eq_Phi hd t hx, sphereMean, dirExp]
    simp only [pow_zero, one_mul]
    exact (integral_uniform_eq hd x fun y => Real.exp (t * inner ℝ x y)).symm
  rw [h0] at h
  have hinj : Function.Injective fun m : ℕ => 2 * m := fun a b hab => by
    dsimp only at hab
    omega
  rw [← hinj.hasSum_iff] at h
  · refine h.congr_fun fun m => ?_
    have h1 := dirMoment_even hd hx hx m
    have hM := (gaussMass_pos (d := d)).ne'
    simp only [Function.comp, add_zero]
    have h2 : ∀ a b c : ℝ, a / b * c = a * (c / b) := fun a b c => by ring
    rw [h2 (t ^ (2 * m)), h1, pow_mul, div_eq_mul_one_div (t ^ 2) (2 * (d : ℝ)), mul_pow]
    field_simp
  · intro k hk
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact absurd ⟨q, rfl⟩ hk
    · rw [add_zero, dirMoment_odd hd, mul_zero, mul_zero]

end CausalAttentionLookupCapacityLogLaw
