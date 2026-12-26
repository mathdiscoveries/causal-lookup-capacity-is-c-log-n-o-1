/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.SphereMoments

/-!
# The exponential moments of a random direction

The exponential moments of the inner product of a random direction with a fixed unit vector of `ℝ^d`, and their
power series.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ}

/-- The integral of `X^j exp (z X)` against `gaussW d`, which is not normalised, for `X = ⟨v, dir e x⟩`. -/
noncomputable def dirExp (e v : Vec d) (j : ℕ) (z : ℝ) : ℝ :=
  ∫ y, inner ℝ v (dir e y) ^ j * Real.exp (z * inner ℝ v (dir e y)) ∂gaussW d

theorem integrable_bounded_dir {e v : Vec d} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun y => f (inner ℝ v (dir e y))) (gaussW d) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  have hm := measurable_dir e
  refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun y => hC _ ?_)
  · exact (hf.measurable.comp (by fun_prop)).aestronglyMeasurable
  · have := abs_inner_dir_le he v y
    rw [hv] at this
    exact abs_le.1 this

theorem hasSum_dirExp {e v : Vec d} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (j : ℕ) (z : ℝ) :
    HasSum (fun k : ℕ => z ^ k / (k.factorial : ℝ) * dirMoment e v (k + j)) (dirExp e v j z) := by
  have hint : ∀ k : ℕ, Integrable (fun y => z ^ k / (k.factorial : ℝ) * inner ℝ v (dir e y) ^ (k + j)) (gaussW d) :=
    fun k => integrable_bounded_dir he hv (f := fun x => z ^ k / (k.factorial : ℝ) * x ^ (k + j)) (by fun_prop)
  have hsum : Summable fun k : ℕ => ∫ y, ‖z ^ k / (k.factorial : ℝ) * inner ℝ v (dir e y) ^ (k + j)‖ ∂gaussW d := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun y => norm_nonneg _) (fun k => ?_)
      ((NormedSpace.expSeries_div_summable (𝔸 := ℝ) |z|).mul_right (gaussMass d))
    rw [gaussMass, ← integral_const_mul]
    refine integral_mono (hint k).norm (integrable_const _) fun y => ?_
    have h2 := abs_inner_dir_le he v y
    rw [hv] at h2
    simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast, mul_one]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) h2)
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have h1 : ∀ y, ∑' k : ℕ, z ^ k / (k.factorial : ℝ) * inner ℝ v (dir e y) ^ (k + j)
      = inner ℝ v (dir e y) ^ j * Real.exp (z * inner ℝ v (dir e y)) := by
    intro y
    have h2 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (z * inner ℝ v (dir e y))).mul_left
      (inner ℝ v (dir e y) ^ j)
    rw [← Real.exp_eq_exp_ℝ] at h2
    rw [← h2.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [mul_pow, pow_add]
    ring
  simp_rw [h1, integral_const_mul] at h
  exact h

end CausalAttentionLookupCapacityLogLaw
