/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Field.GeomSum

/-!
# Proposition 4: key biases

For scores `β⟨q_i, k_j⟩ + c j` with `β > 0`, `c > 0`, unit queries and unit keys, the weights of the earlier keys are
bounded by a geometric series, so the total is close to `n` for large `c`.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open Filter Topology

variable {d n : ℕ} {β c : ℝ}

theorem inner_sub_le {q k k' : Vec d} (hq : ‖q‖ = 1) (hk : ‖k‖ = 1) (hk' : ‖k'‖ = 1) :
    inner ℝ q k' - inner ℝ q k ≤ 2 := by
  have h1 := (abs_le.1 (abs_inner_le_one hq hk')).2
  have h2 := (abs_le.1 (abs_inner_le_one hq hk)).1
  linarith

/-- The geometric series, written with the factor `e^c`. -/
theorem sum_exp_neg_le (hc : 0 < c) (m : ℕ) :
    ∑ j ∈ Finset.range m, Real.exp (c * ((j : ℝ) + 1)) ≤ Real.exp (c * ((m : ℝ) + 1)) / (Real.exp c - 1) := by
  have h1 : 0 < Real.exp c - 1 := by linarith [Real.add_one_lt_exp hc.ne']
  rw [le_div_iff₀ h1]
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul]
    positivity
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul]
    have h2 : Real.exp (c * (((m + 1 : ℕ) : ℝ) + 1)) = Real.exp (c * ((m : ℝ) + 1)) * Real.exp c := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    rw [h2]
    linarith

theorem biased_weight_mem (hβ : 0 < β) (hc : 0 < c) {q k : Fin n → Vec d} (hq : ∀ i, ‖q i‖ = 1)
    (hk : ∀ i, ‖k i‖ = 1) (i : Fin n) :
    1 / (1 + Real.exp (2 * β) / (Real.exp c - 1)) ≤ Real.exp (β * inner ℝ (q i) (k i) + c * ((i : ℕ) + 1)) /
      ∑ j ∈ Finset.Iic i, Real.exp (β * inner ℝ (q i) (k j) + c * ((j : ℕ) + 1)) ∧
    Real.exp (β * inner ℝ (q i) (k i) + c * ((i : ℕ) + 1)) /
      ∑ j ∈ Finset.Iic i, Real.exp (β * inner ℝ (q i) (k j) + c * ((j : ℕ) + 1)) ≤ 1 := by
  have h1 : 0 < Real.exp c - 1 := by linarith [Real.add_one_lt_exp hc.ne']
  set N := Real.exp (β * inner ℝ (q i) (k i) + c * ((i : ℕ) + 1)) with hN
  have hN0 : 0 < N := Real.exp_pos _
  have h2 : ∑ j ∈ Finset.Iic i, Real.exp (β * inner ℝ (q i) (k j) + c * ((j : ℕ) + 1))
      = N + ∑ j ∈ Finset.Iio i, Real.exp (β * inner ℝ (q i) (k j) + c * ((j : ℕ) + 1)) := by
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
  have h3 : 0 ≤ ∑ j ∈ Finset.Iio i, Real.exp (β * inner ℝ (q i) (k j) + c * ((j : ℕ) + 1)) :=
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have h4 : ∑ j ∈ Finset.Iio i, Real.exp (β * inner ℝ (q i) (k j) + c * ((j : ℕ) + 1))
      ≤ N * (Real.exp (2 * β) / (Real.exp c - 1)) := by
    have h5 : ∀ j ∈ Finset.Iio i, Real.exp (β * inner ℝ (q i) (k j) + c * ((j : ℕ) + 1))
        ≤ Real.exp (β * inner ℝ (q i) (k i) + 2 * β) * Real.exp (c * ((j : ℕ) + 1)) := fun j _ => by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := inner_sub_le (hq i) (hk i) (hk j)
      nlinarith
    refine (Finset.sum_le_sum h5).trans ?_
    rw [← Finset.mul_sum]
    have h6 : ∑ j ∈ Finset.Iio i, Real.exp (c * (((j : ℕ) : ℝ) + 1))
        = ∑ j ∈ Finset.range (i : ℕ), Real.exp (c * ((j : ℝ) + 1)) := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
      rfl
    rw [h6]
    refine (mul_le_mul_of_nonneg_left (sum_exp_neg_le hc i) (Real.exp_pos _).le).trans_eq ?_
    rw [hN, Real.exp_add, Real.exp_add]
    ring
  rw [h2]
  have h7 : 0 < 1 + Real.exp (2 * β) / (Real.exp c - 1) := by positivity
  constructor
  · rw [div_le_div_iff₀ h7 (by linarith)]
    linarith
  · exact div_le_one_of_le₀ (by linarith) (by linarith)

theorem biasedTotal_mem (hβ : 0 < β) (hc : 0 < c) {q k : Fin n → Vec d} (hq : ∀ i, ‖q i‖ = 1)
    (hk : ∀ i, ‖k i‖ = 1) :
    (n : ℝ) / (1 + Real.exp (2 * β) / (Real.exp c - 1)) ≤ biasedTotal β c q k ∧ biasedTotal β c q k ≤ n := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (biased_weight_mem hβ hc hq hk i).1
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (biased_weight_mem hβ hc hq hk i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_one_div] at h1 h2
  exact ⟨h1, h2⟩

theorem tendsto_bias_bound (β : ℝ) (n : ℕ) :
    Tendsto (fun c : ℝ => (n : ℝ) / (1 + Real.exp (2 * β) / (Real.exp c - 1))) atTop (𝓝 (n : ℝ)) := by
  have h1 : Tendsto (fun c : ℝ => Real.exp c - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop
  have h2 := (h1.const_div_atTop (Real.exp (2 * β))).const_add 1
  have h3 := (tendsto_const_nhds (x := (n : ℝ))).div h2 (by norm_num)
  rwa [add_zero, div_one] at h3

/-- Proposition 4. Let `β > 0`, and let the scores be `β⟨q_i, k_j⟩ + c j`. For every `c > 0` and all unit queries
and keys, the total lies between `n / (1 + e^{2β}/(e^c - 1))` and `n`. The lower bound tends to `n` as `c → ∞`, and
so does the total for any fixed unit queries and keys. -/
theorem key_biases (d : ℕ) (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    (∀ c : ℝ, 0 < c → ∀ q k : Fin n → Vec d, (∀ i, ‖q i‖ = 1) → (∀ i, ‖k i‖ = 1) →
      (n : ℝ) / (1 + Real.exp (2 * β) / (Real.exp c - 1)) ≤ biasedTotal β c q k ∧
      biasedTotal β c q k ≤ n) ∧
    Tendsto (fun c : ℝ => (n : ℝ) / (1 + Real.exp (2 * β) / (Real.exp c - 1))) atTop (𝓝 (n : ℝ)) ∧
    ∀ q k : Fin n → Vec d, (∀ i, ‖q i‖ = 1) → (∀ i, ‖k i‖ = 1) →
      Tendsto (fun c : ℝ => biasedTotal β c q k) atTop (𝓝 (n : ℝ)) := by
  refine ⟨fun c hc q k hq hk => biasedTotal_mem hβ hc hq hk, tendsto_bias_bound β n, fun q k hq hk => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_bias_bound β n) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc using (biasedTotal_mem hβ hc hq hk).1
  · filter_upwards [eventually_gt_atTop 0] with c hc using (biasedTotal_mem hβ hc hq hk).2

end CausalAttentionLookupCapacityLogLaw
