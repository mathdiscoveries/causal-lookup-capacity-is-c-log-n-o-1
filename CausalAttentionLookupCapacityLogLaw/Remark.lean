/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Sphere

/-!
# The remark after Step 2: why the query is moved

Let `d ≥ 1` and let `β` be large. For the unit vectors `q = -k` and `k` the midpoint is the centre of the sphere, and
there the potential of the uniform measure is less than its energy. So the estimate of Step 2 cannot be made at the
midpoint of the original query and its key. No other file uses this.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ}

theorem uniformSphere_cap_pos (hd : 1 ≤ d) {k : Vec d} (hk : ‖k‖ = 1) (a : ℝ) (ha : a < 1) :
    0 < (uniformSphere d).real {y : Metric.sphere (0 : Vec d) 1 | a < inner ℝ k (y : Vec d)} := by
  have := isProbabilityMeasure_uniformSphere hd
  have hopen : IsOpen {y : Metric.sphere (0 : Vec d) 1 | a < inner ℝ k (y : Vec d)} :=
    isOpen_lt continuous_const (by fun_prop)
  have hne : {y : Metric.sphere (0 : Vec d) 1 | a < inner ℝ k (y : Vec d)}.Nonempty :=
    ⟨⟨k, by simpa using hk⟩, by simpa [hk] using ha⟩
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (hopen.measure_pos _ hne).ne'

/-- The remark after Step 2 of the written proof, for the pair `q = -k`. -/
theorem exists_midpoint_potential_lt (hd : 1 ≤ d) {k : Vec d} (hk : ‖k‖ = 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      potential β (sphereLaw d) (mid (-k) k) < energy β (sphereLaw d) := by
  have := isProbabilityMeasure_uniformSphere hd
  have hc := uniformSphere_cap_pos hd hk (3 / 4) (by norm_num)
  set c := (uniformSphere d).real {y : Metric.sphere (0 : Vec d) 1 | 3 / 4 < inner ℝ k (y : Vec d)}
  have hc1 : c ≤ 1 := measureReal_le_one
  have hl := Real.log_nonpos hc.le hc1
  refine ⟨1 - 4 * Real.log c, by linarith, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have h1 : potential β (sphereLaw d) (mid (-k) k) = Real.exp (-(β / 2)) := by
    rw [potential, integral_sphereLaw]
    have h : ∀ y : Metric.sphere (0 : Vec d) 1, gaussKernel β (mid (-k) k) (y : Vec d) = Real.exp (-(β / 2)) :=
      fun y => by
        rw [gaussKernel, mid, neg_add_cancel, smul_zero, zero_sub, norm_neg, norm_eq_of_mem_sphere y]
        norm_num
    simp [h]
  have h2 : Real.exp (β * (3 / 4)) * c ≤ sphereMean β k := by
    have h3 := mul_meas_ge_le_integral_of_nonneg (μ := uniformSphere d)
      (f := fun y => Real.exp (β * inner ℝ k (y : Vec d)))
      (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)
      (integrable_of_continuous hd (by fun_prop)) (Real.exp (β * (3 / 4)))
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => ?_) (Real.exp_pos _).le) h3
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hy) hβ0.le)
  rw [h1, energy_sphereLaw hd, capacityConst, one_div_div, ← sphereMean_eq_Phi hd β hk, lt_div_iff₀ (Real.exp_pos _),
    ← Real.exp_add]
  refine lt_of_lt_of_le ?_ h2
  rw [← Real.exp_log hc, ← Real.exp_add]
  exact Real.exp_lt_exp.2 (by linarith)

end CausalAttentionLookupCapacityLogLaw
