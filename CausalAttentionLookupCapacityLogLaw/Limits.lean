/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Elementary limits

Step 5 of the written proof and Corollary 3, for real sequences and numbers.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open Filter Topology

/-- The comparison of `log(1 + nE)/E` with `log(n)/E` in Step 5, with `C = 1/E`. Only this side is needed. -/
theorem log_lower {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) :
    C * Real.log n - C * Real.log C ≤ C * Real.log (1 + n / C) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_sub, ← Real.log_div hn0.ne' hC.ne']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hC.le

/-- Puts the lower and the upper bound of Step 5 together. -/
theorem abs_sub_le_of_bounds {C A a L : ℝ} (h1 : L - C * Real.log C ≤ a) (h2 : a ≤ L + A) :
    |a - L| ≤ |A| + |C * Real.log C| := by
  have h3 := le_abs_self A
  have h4 := le_abs_self (C * Real.log C)
  have h5 := abs_nonneg A
  have h6 := abs_nonneg (C * Real.log C)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_div_log {a : ℕ → ℝ} {C B : ℝ} (h : ∀ n : ℕ, 1 ≤ n → |a n - C * Real.log n| ≤ B) :
    Tendsto (fun n : ℕ => a n / Real.log n) atTop (𝓝 C) := by
  have h1 : Tendsto (fun n : ℕ => B / Real.log n) atTop (𝓝 0) := tendsto_log_nat.const_div_atTop B
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ h1
  filter_upwards [eventually_ge_atTop 1, tendsto_log_nat.eventually_gt_atTop 0] with n hn hl
  have h2 : a n / Real.log n - C = (a n - C * Real.log n) / Real.log n := by field_simp
  rw [Real.dist_eq, h2, abs_div, abs_of_pos hl]
  exact div_le_div_of_nonneg_right (h n hn) hl.le

/-- The lower bound for a head without a mask tends to `C`. -/
theorem tendsto_unmasked_lower {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => (n : ℝ) / (1 + ((n : ℝ) - 1) / C)) atTop (𝓝 C) := by
  have h1 : Tendsto (fun n : ℕ => (1 - 1 / C) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have h2 : Tendsto (fun n : ℕ => 1 / ((1 - 1 / C) / (n : ℝ) + 1 / C)) atTop (𝓝 C) := by
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div (h1.add_const (1 / C)) (by positivity)
    rwa [zero_add, one_div_one_div] at h3
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : (1 - 1 / C) / (n : ℝ) + 1 / C = (1 + ((n : ℝ) - 1) / C) / n := by
    field_simp
    ring
  rw [h4, one_div_div]

/-- The tangent line of `log` at `2a`, in the proof of Corollary 3. -/
theorem le_of_le_log {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≤ a * Real.log x + b) :
    x ≤ 2 * a * (Real.log (2 * a) - 1) + 2 * b := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx (by positivity : 0 < 2 * a))
  rw [Real.log_div hx.ne' (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (x / (2 * a) - 1) = x / 2 - a := by field_simp
  linarith

end CausalAttentionLookupCapacityLogLaw
