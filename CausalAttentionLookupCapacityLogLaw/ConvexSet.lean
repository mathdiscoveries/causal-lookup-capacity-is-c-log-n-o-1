/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.EnergyMin
public import CausalAttentionLookupCapacityLogLaw.Greedy
public import CausalAttentionLookupCapacityLogLaw.Attained

/-!
# Theorem 2: compact convex sets

The bounds for `S_n(X)` and `S_n^=(X)`, where `X` is a nonempty compact convex subset of `ℝ^d`, `β > 0` and `n ≥ 1`.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ} {β : ℝ}

theorem mid_mem {X : Set (Vec d)} (hX : Convex ℝ X) {x y : Vec d} (hx : x ∈ X) (hy : y ∈ X) : mid x y ∈ X := by
  have h := hX hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [← smul_add] at h

theorem distTotal_le (hβ : 0 < β) {X : Set (Vec d)} (hcomp : IsCompact X) (hconv : Convex ℝ X) {n : ℕ} (hn : 1 ≤ n)
    {q k : Fin n → Vec d} (hq : ∀ i, q i ∈ X) (hk : ∀ i, k i ∈ X) :
    distTotal β q k ≤ (Real.log n + β * Metric.diam X ^ 2 + (d : ℝ) / 4) / minEnergy β X + 1 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨μ, hμ, h0, hE, hU, -⟩ := exists_minimizer hβ hcomp ⟨_, hk 0⟩
  have hX : ∀ᵐ x ∂μ, x ∈ X := by
    rw [ae_iff]
    exact h0
  have h1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ X ∧ p.2 ∈ X :=
    (Measure.quasiMeasurePreserving_fst.ae hX).and (Measure.quasiMeasurePreserving_snd.ae hX)
  have hK := integrable_gaussKernel_prod (μ := μ) hβ
  have hle : ∀ᵐ p ∂(μ.prod μ), gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k 0‖ ^ 2
      ≤ Metric.diam X ^ 2 * gaussKernel β p.1 p.2 := by
    filter_upwards [h1] with p hp
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (gaussKernel_pos _ _).le
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hcomp.isBounded (mid_mem hconv hp.1 hp.2) (hk 0)
  have i1 : Integrable (fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k 0‖ ^ 2) (μ.prod μ) := by
    refine (hK.const_mul (Metric.diam X ^ 2)).mono'
      (continuous_gaussKernel.mul (by unfold mid; fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hle] with p hp
    rwa [Real.norm_of_nonneg (mul_nonneg (gaussKernel_pos _ _).le (sq_nonneg _))]
  have h2 := sum_potential_ratio_le (μ := μ) hβ q k (R := Metric.diam X ^ 2)
    (fun i => by
      rw [hE]
      exact hU _ (mid_mem hconv (hq i) (hk i))) i1 (by
      refine (integral_mono_ae i1 (hK.const_mul _) hle).trans_eq ?_
      rw [integral_const_mul, ← energy_eq_prod hβ])
  have h3 : (Finset.Iic (0 : Fin (n + 1))) = {0} := by
    ext j
    simp
  rw [distTotal, Fin.sum_univ_succ, h3, Finset.sum_singleton, div_self (gaussKernel_pos _ _).ne']
  rw [hE] at h2
  push_cast
  linarith

theorem minEnergy_pos (hβ : 0 < β) {X : Set (Vec d)} (hcomp : IsCompact X) (hne : X.Nonempty) : 0 < minEnergy β X := by
  obtain ⟨μ, hμ, -, hE, -⟩ := exists_minimizer hβ hcomp hne
  exact hE ▸ (energy_mem hβ).1

/-- Theorem 2, the bounds. Let `X` be a nonempty compact convex subset of `ℝ^d` with diameter `D`, let `β > 0`
and `n ≥ 1`. The minimal energy `E = E(X)` is attained and positive, the maxima `S_n^=(X)` and `S_n(X)` exist, and
`log(1 + n E)/E ≤ S_n^=(X) ≤ S_n(X) ≤ (log n + β D² + d/4)/E + 1`. -/
theorem convex_bounds (d : ℕ) (β : ℝ) (hβ : 0 < β) (X : Set (Vec d)) (hne : X.Nonempty)
    (hcomp : IsCompact X) (hconv : Convex ℝ X) (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (energyValues β X) (minEnergy β X) ∧
    0 < minEnergy β X ∧
    IsGreatest (tiedDistValues β X n) (tiedDistMax β X n) ∧
    IsGreatest (distValues β X n) (distMax β X n) ∧
    Real.log (1 + n * minEnergy β X) / minEnergy β X ≤ tiedDistMax β X n ∧
    tiedDistMax β X n ≤ distMax β X n ∧
    distMax β X n ≤
      (Real.log n + β * Metric.diam X ^ 2 + (d : ℝ) / 4) / minEnergy β X + 1 := by
  have hE := minEnergy_pos hβ hcomp hne
  have h1 := isGreatest_tiedDistMax (β := β) (n := n) hcomp hne
  have h2 := isGreatest_distMax (β := β) (n := n) hcomp hne
  refine ⟨isLeast_minEnergy hβ hcomp hne, hE, h1, h2, ?_, ?_, ?_⟩
  · obtain ⟨μ, hμ, -, -, -, h3⟩ := exists_minimizer hβ hcomp hne
    obtain ⟨k, hk, h4, -⟩ := exists_distTotal_ge hβ h3 hE (fun x hx => hx.2) n
    exact h4.trans (h1.2 ⟨k, fun i => (hk i).1, rfl⟩)
  · obtain ⟨k, hk, h3⟩ := h1.1
    exact h2.2 ⟨k, k, hk, hk, h3⟩
  · obtain ⟨q, k, hq, hk, h3⟩ := h2.1
    rw [h3]
    exact distTotal_le hβ hcomp hconv hn hq hk

end CausalAttentionLookupCapacityLogLaw
