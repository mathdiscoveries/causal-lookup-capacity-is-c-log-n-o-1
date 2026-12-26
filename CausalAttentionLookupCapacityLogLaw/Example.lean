/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Numerics
public import CausalAttentionLookupCapacityLogLaw.SphereLaw

/-!
# Remark 5: the additive term cannot be `1`

The example with `d = 2`, `β = 20` and `n = 150`. The keys are at the angles `4i/149`, and each query is one radian
ahead of its key. The weight of query `i` on key `i` depends on `i` only through a sum of `i + 1` exponentials.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

/-- The point of the unit circle at the angle `a`. -/
noncomputable def circlePoint (a : ℝ) : Vec 2 := !₂[Real.cos a, Real.sin a]

theorem norm_circlePoint (a : ℝ) : ‖circlePoint a‖ = 1 := by
  simp [circlePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem inner_circlePoint (a b : ℝ) : inner ℝ (circlePoint a) (circlePoint b) = Real.cos (a - b) := by
  rw [Real.cos_sub]
  simp [circlePoint, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The number `e^{20 (cos(1 + 4m/149) + 1)}`. -/
noncomputable def arcTerm (m : ℕ) : ℝ := Real.exp (20 * (Real.cos (1 + 4 * (m : ℝ) / 149) + 1))

theorem arcTerm_pos (m : ℕ) : 0 < arcTerm m := Real.exp_pos _

theorem causalTotal_arc :
    causalTotal 20 (fun i : Fin 150 => circlePoint (4 * (i : ℕ) / 149 + 1)) (fun i => circlePoint (4 * (i : ℕ) / 149))
      = ∑ i ∈ Finset.range 150, arcTerm 0 / ∑ m ∈ Finset.range (i + 1), arcTerm m := by
  rw [Finset.sum_range, causalTotal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ m : ℕ, m ≤ (i : ℕ) →
      Real.exp (20 * inner ℝ (circlePoint (4 * (i : ℕ) / 149 + 1)) (circlePoint (4 * (m : ℝ) / 149))) * Real.exp 20
        = arcTerm ((i : ℕ) - m) := fun m hm => by
    rw [inner_circlePoint, arcTerm, ← Real.exp_add, Nat.cast_sub hm]
    ring_nf
  have h2 : ∑ j ∈ Finset.Iic i, Real.exp (20 * inner ℝ (circlePoint (4 * (i : ℕ) / 149 + 1))
      (circlePoint (4 * ((j : ℕ) : ℝ) / 149)))
      = ∑ m ∈ Finset.range ((i : ℕ) + 1), Real.exp (20 * inner ℝ (circlePoint (4 * (i : ℕ) / 149 + 1))
        (circlePoint (4 * (m : ℝ) / 149))) := by
    have h3 : Finset.range ((i : ℕ) + 1) = (Finset.Iic i).map Fin.valEmbedding := by
      rw [Fin.map_valEmbedding_Iic]
      ext x
      simp
    rw [h3, Finset.sum_map]
    rfl
  rw [h2, ← mul_div_mul_right _ _ (Real.exp_pos 20).ne', h1 _ le_rfl, Nat.sub_self, Finset.sum_mul]
  congr 1
  rw [← Finset.sum_range_reflect arcTerm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h4 : m ≤ (i : ℕ) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [h1 m h4, Nat.add_sub_cancel]

/-- Partial sums of the table. -/
def entrySum (i : ℕ) : ℕ := ∑ m ∈ Finset.range (i + 1), expEntry m

theorem arc_check : 570924120000 ≤ ∑ i ∈ Finset.range 150, 10 ^ 10 * expEntry 0 / (entrySum i + 2 * (i + 1)) ∧
    ∑ i ∈ Finset.range 150, (10 ^ 10 * (expEntry 0 + 2) / entrySum i + 1) ≤ 570924130000 ∧
    ∀ i < 150, 0 < entrySum i := by
  decide +kernel

theorem arcSum_mem {i : ℕ} (hi : i < 150) :
    (entrySum i : ℝ) ≤ ∑ m ∈ Finset.range (i + 1), arcTerm m ∧
      ∑ m ∈ Finset.range (i + 1), arcTerm m ≤ ((entrySum i + 2 * (i + 1) : ℕ) : ℝ) := by
  have h : ∀ m ∈ Finset.range (i + 1), m < 150 := fun m hm => by
    have := Finset.mem_range.1 hm
    omega
  constructor
  · rw [entrySum]
    push_cast
    exact Finset.sum_le_sum fun m hm => (exp_cos_mem (h m hm)).1
  · refine (Finset.sum_le_sum fun m hm => (exp_cos_mem (h m hm)).2).trans_eq ?_
    rw [Finset.sum_add_distrib, entrySum]
    push_cast
    simp
    ring

theorem arc_total_mem :
    57.092412 ≤ ∑ i ∈ Finset.range 150, arcTerm 0 / ∑ m ∈ Finset.range (i + 1), arcTerm m ∧
      ∑ i ∈ Finset.range 150, arcTerm 0 / ∑ m ∈ Finset.range (i + 1), arcTerm m ≤ 57.092413 := by
  obtain ⟨h1, h2, h3⟩ := arc_check
  have h0 := exp_cos_mem (m := 0) (by norm_num)
  change (expEntry 0 : ℝ) ≤ arcTerm 0 ∧ arcTerm 0 ≤ expEntry 0 + 2 at h0
  have hS : ∀ i, 0 < ∑ m ∈ Finset.range (i + 1), arcTerm m := fun i =>
    Finset.sum_pos (fun m _ => arcTerm_pos m) ⟨0, by simp⟩
  constructor
  · have h4 : ∀ i ∈ Finset.range 150, ((10 ^ 10 * expEntry 0 / (entrySum i + 2 * (i + 1)) : ℕ) : ℝ)
        ≤ 10 ^ 10 * (arcTerm 0 / ∑ m ∈ Finset.range (i + 1), arcTerm m) := fun i hi => by
      refine Nat.cast_div_le.trans ?_
      rw [← mul_div_assoc]
      refine div_le_div₀ (by have := arcTerm_pos 0; positivity) ?_ (hS i) (arcSum_mem (Finset.mem_range.1 hi)).2
      push_cast
      linarith [h0.1]
    have h5 := Finset.sum_le_sum h4
    rw [← Finset.mul_sum] at h5
    have h6 : (570924120000 : ℝ) ≤ ((∑ i ∈ Finset.range 150, 10 ^ 10 * expEntry 0 / (entrySum i + 2 * (i + 1)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_sum] at h6
    linarith
  · have h4 : ∀ i ∈ Finset.range 150, 10 ^ 10 * (arcTerm 0 / ∑ m ∈ Finset.range (i + 1), arcTerm m)
        ≤ ((10 ^ 10 * (expEntry 0 + 2) / entrySum i + 1 : ℕ) : ℝ) := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have hp : (0 : ℝ) < entrySum i := by exact_mod_cast h3 i hi'
      have h7 : ((10 ^ 10 * (expEntry 0 + 2) : ℕ) : ℝ) / entrySum i ≤ ((10 ^ 10 * (expEntry 0 + 2) / entrySum i + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hp]
        have := (Nat.lt_div_mul_add (a := 10 ^ 10 * (expEntry 0 + 2)) (h3 i hi')).le
        have h8 : 10 ^ 10 * (expEntry 0 + 2) ≤ (10 ^ 10 * (expEntry 0 + 2) / entrySum i + 1) * entrySum i := by
          rw [add_mul, one_mul]
          exact this
        exact_mod_cast h8
      refine le_trans ?_ h7
      rw [← mul_div_assoc]
      refine div_le_div₀ (by positivity) ?_ hp (arcSum_mem hi').1
      push_cast
      linarith [h0.2]
    have h5 := Finset.sum_le_sum h4
    rw [← Finset.mul_sum] at h5
    have h6 : ((∑ i ∈ Finset.range 150, (10 ^ 10 * (expEntry 0 + 2) / entrySum i + 1) : ℕ) : ℝ) ≤ 570924130000 := by
      exact_mod_cast h2
    rw [Nat.cast_sum] at h6
    linarith

/-! ## The constant `C_2(20)` and `log 150` -/

theorem Phi_two_series : HasSum (fun m : ℕ => (100 : ℝ) ^ m / (m.factorial : ℝ) ^ 2) (Phi 2 20) := by
  refine (hasSum_Phi (d := 2) (by norm_num) 20).congr_fun fun m => ?_
  have h : ∏ j ∈ Finset.range m, 1 / (1 + 2 * (j : ℝ) / (2 : ℕ)) = 1 / (m.factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  rw [h]
  norm_num
  ring

theorem Phi_two_mem : 43558282 ≤ Phi 2 20 ∧ Phi 2 20 ≤ 43558283 := by
  have h := Phi_two_series
  constructor
  · refine le_trans ?_ (sum_le_hasSum (Finset.range 40) (fun m _ => (by positivity : (0 : ℝ) ≤ 100 ^ m / (m.factorial : ℝ) ^ 2)) h)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have h1 := (hasSum_nat_add_iff' 40).2 h
    have h2 : ∀ m : ℕ, (100 : ℝ) ^ (m + 40) / ((m + 40).factorial : ℝ) ^ 2 ≤ 1 / 10 * (1 / 2) ^ m := fun m => by
      induction m with
      | zero => norm_num [Nat.factorial]
      | succ m ih =>
        have h3 : (100 : ℝ) ^ (m + 1 + 40) / ((m + 1 + 40).factorial : ℝ) ^ 2
            = 100 ^ (m + 40) / ((m + 40).factorial : ℝ) ^ 2 * (100 / ((m : ℝ) + 41) ^ 2) := by
          rw [show m + 1 + 40 = m + 40 + 1 by ring, Nat.factorial_succ]
          push_cast
          field_simp
          ring
        rw [h3, pow_succ (1 / 2 : ℝ) m, ← mul_assoc (1 / 10 : ℝ)]
        refine mul_le_mul ih ?_ (by positivity) (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    have h4 := hasSum_le h2 h1 (hasSum_geometric_two.mul_left (1 / 10))
    have h5 : ∑ m ∈ Finset.range 40, (100 : ℝ) ^ m / (m.factorial : ℝ) ^ 2 ≤ 43558282.56 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith

theorem exp_twenty_mem : 485165195 ≤ Real.exp 20 ∧ Real.exp 20 ≤ 485165197 := by
  have h1 := le_exp_of_check (t := 485165195) (u := 10 ^ 16) (by decide +kernel)
  have h2 := exp_le_of_check (t := 485165197) (u := 10 ^ 16) (by norm_num) (by decide +kernel)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

theorem log_mem : 5.0106352 ≤ Real.log 150 ∧ Real.log 150 ≤ 5.0106354 := by
  have h1 := exp_le_of_check (t := 150) (u := 2505317600000000) (by norm_num) (by decide +kernel)
  have h2 := le_exp_of_check (t := 150) (u := 2505317700000000) (by decide +kernel)
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    norm_num at h1 ⊢
    exact h1
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    norm_num at h2 ⊢
    exact h2

theorem one_add_const_mem :
    56.8099 ≤ 1 + capacityConst 2 20 * Real.log 150 ∧ 1 + capacityConst 2 20 * Real.log 150 ≤ 56.8101 := by
  obtain ⟨p1, p2⟩ := Phi_two_mem
  obtain ⟨e1, e2⟩ := exp_twenty_mem
  obtain ⟨l1, l2⟩ := log_mem
  have hp : 0 < Phi 2 20 := by linarith
  have c1 : 11.138299 ≤ capacityConst 2 20 := by
    rw [capacityConst, le_div_iff₀ hp]
    linarith
  have c2 : capacityConst 2 20 ≤ 11.1383 := by
    rw [capacityConst, div_le_iff₀ hp]
    linarith
  constructor <;> nlinarith

/-- For `d = 2`, `β = 20` and `n = 150`, take the keys at the angles `4i/149`, `i = 0, …, 149`, and each query one
radian ahead of its key. All these vectors are unit vectors. Their total is `57.092` and `1 + C log n` is `56.810`,
both up to an error below `0.001`, so the total is larger than `1 + C log n`. -/
theorem additive_term_one_fails :
    ∃ q k : Fin 150 → Vec 2,
      (∀ i, k i = !₂[Real.cos (4 * (i : ℕ) / 149), Real.sin (4 * (i : ℕ) / 149)]) ∧
      (∀ i, q i = !₂[Real.cos (4 * (i : ℕ) / 149 + 1), Real.sin (4 * (i : ℕ) / 149 + 1)]) ∧
      (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧
      |causalTotal 20 q k - 57.092| < 0.001 ∧
      |1 + capacityConst 2 20 * Real.log 150 - 56.810| < 0.001 ∧
      1 + capacityConst 2 20 * Real.log 150 < causalTotal 20 q k := by
  refine ⟨fun i => circlePoint (4 * (i : ℕ) / 149 + 1), fun i => circlePoint (4 * (i : ℕ) / 149), fun i => rfl,
    fun i => rfl, fun i => norm_circlePoint _, fun i => norm_circlePoint _, ?_⟩
  rw [causalTotal_arc]
  obtain ⟨h1, h2⟩ := arc_total_mem
  obtain ⟨h3, h4⟩ := one_add_const_mem
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith

end CausalAttentionLookupCapacityLogLaw
