/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Basic
public import CausalAttentionLookupCapacityLogLaw.Potential
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Step 4 of the written proof: greedy keys

Let `β > 0`, and let `μ` be a Borel probability measure on `ℝ^d` whose potential is equal to its energy `E` at every
point of a set `Y` of full measure. Keys chosen one after the other in `Y`, each with a kernel sum to the earlier keys
that is at most the mean, give the lower bounds for heads with a causal mask and without a mask when every query equals
its key.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ} {β : ℝ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

/-- The greedy choice. The second estimate is the double sum that Step 6 of the written proof uses. -/
theorem exists_greedy (hβ : 0 < β) {Y : Set (Vec d)} (hY : μ Yᶜ = 0) {E : ℝ} (hU : ∀ x ∈ Y, potential β μ x = E)
    (n : ℕ) : ∃ k : Fin n → Vec d, (∀ i, k i ∈ Y) ∧
      (∀ i, ∑ j ∈ Finset.Iic i, gaussKernel β (k i) (k j) ≤ 1 + (i : ℕ) * E) ∧
      ∑ i, ∑ j, gaussKernel β (k i) (k j) ≤ n + n * (n - 1) * E := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, h1, h2⟩ := ih
    obtain ⟨x, hx, h3⟩ := exists_notMem_null_le_integral (μ := μ) (N := Yᶜ)
      (f := fun x => ∑ j, gaussKernel β (k j) x) (integrable_finsetSum _ fun j _ => integrable_gaussKernel hβ (k j)) hY
    rw [integral_finsetSum _ fun j _ => integrable_gaussKernel hβ (k j)] at h3
    have h4 : ∑ j, ∫ y, gaussKernel β (k j) y ∂μ = n * E :=
      (Finset.sum_congr rfl fun j _ => hU (k j) (hk j)).trans (by simp)
    rw [h4] at h3
    have hs : ∑ j, gaussKernel β x (k j) ≤ n * E := by simpa only [gaussKernel_comm x] using h3
    refine ⟨Fin.snoc k x, fun i => ?_, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hx
      | cast i => simpa using hk i
    · induction i using Fin.lastCases with
      | last =>
        have : (Finset.Iic (Fin.last n)) = Finset.univ := by
          ext j
          simp [Fin.le_last]
        rw [this, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, Fin.snoc_castSucc, gaussKernel_self, Fin.val_last]
        linarith
      | cast i =>
        rw [← Fin.map_castSuccEmb_Iic, Finset.sum_map]
        simpa using h1 i
    · simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, gaussKernel_self, Finset.sum_add_distrib]
      push_cast
      have h5 : ∑ i, gaussKernel β (k i) x ≤ n * E := h3
      linarith

theorem log_step_le {E : ℝ} (hE : 0 < E) (i : ℕ) :
    Real.log (1 + (i + 1 : ℕ) * E) / E - Real.log (1 + i * E) / E ≤ 1 / (1 + i * E) := by
  have h1 : 0 < 1 + i * E := by positivity
  have h2 : 0 < 1 + (i + 1 : ℕ) * E := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at h
  rw [← sub_div, div_le_iff₀ hE]
  refine h.trans_eq ?_
  push_cast
  field_simp
  ring

/-- The comparison of the sum with `∫ dt/(1 + tE)`. -/
theorem log_le_sum {E : ℝ} (hE : 0 < E) (n : ℕ) :
    Real.log (1 + n * E) / E ≤ ∑ i : Fin n, 1 / (1 + (i : ℕ) * E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith [log_step_le hE n]

theorem exists_distTotal_ge (hβ : 0 < β) {Y : Set (Vec d)} (hY : μ Yᶜ = 0) {E : ℝ} (hE : 0 < E)
    (hU : ∀ x ∈ Y, potential β μ x = E) (n : ℕ) : ∃ k : Fin n → Vec d, (∀ i, k i ∈ Y) ∧
      Real.log (1 + n * E) / E ≤ distTotal β k k ∧
      (1 ≤ n → n / (1 + (n - 1) * E) ≤ ∑ i, gaussKernel β (k i) (k i) / ∑ j, gaussKernel β (k i) (k j)) := by
  obtain ⟨k, hk, h1, h2⟩ := exists_greedy hβ hY hU n
  refine ⟨k, hk, (log_le_sum hE n).trans (Finset.sum_le_sum fun i _ => ?_), fun hn => ?_⟩
  · rw [gaussKernel_self]
    exact one_div_le_one_div_of_le (Finset.sum_pos (fun j _ => gaussKernel_pos _ _) ⟨i, Finset.mem_Iic.2 le_rfl⟩) (h1 i)
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hT : 0 < 1 + ((n : ℝ) - 1) * E := by nlinarith
    set A := 1 + ((n : ℝ) - 1) * E with hA
    have h3 : ∀ i : Fin n, 2 / A - (∑ j, gaussKernel β (k i) (k j)) / A ^ 2
        ≤ gaussKernel β (k i) (k i) / ∑ j, gaussKernel β (k i) (k j) := fun i => by
      rw [gaussKernel_self]
      have hR : 0 < ∑ j, gaussKernel β (k i) (k j) := Finset.sum_pos (fun j _ => gaussKernel_pos _ _) ⟨i, Finset.mem_univ i⟩
      generalize ∑ j, gaussKernel β (k i) (k j) = R at hR
      have h4 : 1 / R - (2 / A - R / A ^ 2) = (A - R) ^ 2 / (R * A ^ 2) := by
        field_simp
        ring
      have h5 : 0 ≤ (A - R) ^ 2 / (R * A ^ 2) := by positivity
      linarith
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => h3 i)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div (f := fun i => ∑ j, gaussKernel β (k i) (k j))]
    have h6 : (∑ i, ∑ j, gaussKernel β (k i) (k j)) / A ^ 2 ≤ (n * A) / A ^ 2 := by
      refine div_le_div_of_nonneg_right (h2.trans_eq ?_) (sq_nonneg _)
      rw [hA]
      ring
    have h7 : n * A / A ^ 2 = n / A := by field_simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : (n : ℝ) * (2 / A) = n / A + n / A := by ring
    linarith

end CausalAttentionLookupCapacityLogLaw
