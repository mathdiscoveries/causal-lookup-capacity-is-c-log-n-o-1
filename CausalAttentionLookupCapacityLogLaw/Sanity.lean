/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Main
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FinCases

/-!
# Sanity tests

1. For each compared theorem with hypotheses, objects that satisfy them.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

Most tests use the plane, `d = 2`. The largest totals on the sphere are evaluated at `β = 0`, where every causally
masked total is a harmonic number and `C = 1`. Those on a set `X` are evaluated for `X = {0}`.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalAttentionLookupCapacityLogLaw

namespace Sanity

/-! ## Hypotheses of the compared theorems -/

theorem causal_lookup_log_law_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d) (β : ℝ) (_ : 0 < β), True :=
  ⟨2, le_rfl, 1, one_pos, trivial⟩

theorem sphere_mean_constant_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d) (β : ℝ) (_ : 0 < β) (x : Vec d) (_ : ‖x‖ = 1), True :=
  ⟨2, le_rfl, 1, one_pos, EuclideanSpace.single 0 1, by simp, trivial⟩

theorem unmasked_capacity_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d) (β : ℝ) (_ : 0 < β) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨2, le_rfl, 1, one_pos, 1, le_rfl, trivial⟩

theorem sphere_bounds_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d) (β : ℝ) (_ : 0 < β) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨2, le_rfl, 1, one_pos, 1, le_rfl, trivial⟩

theorem sphere_asymptotics_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d) (β : ℝ) (_ : 0 < β), True :=
  ⟨2, le_rfl, 1, one_pos, trivial⟩

/-- The set `X = {0}` in the plane. -/
theorem convex_bounds_nonvacuous :
    ∃ (d : ℕ) (β : ℝ) (_ : 0 < β) (X : Set (Vec d)) (_ : X.Nonempty) (_ : IsCompact X) (_ : Convex ℝ X)
      (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨2, 1, one_pos, {0}, Set.singleton_nonempty 0, isCompact_singleton, convex_singleton 0, 1, le_rfl, trivial⟩

/-- The set `X = {0}` in the plane. -/
theorem convex_asymptotics_nonvacuous :
    ∃ (d : ℕ) (β : ℝ) (_ : 0 < β) (X : Set (Vec d)) (_ : X.Nonempty) (_ : IsCompact X) (_ : Convex ℝ X),
      True :=
  ⟨2, 1, one_pos, {0}, Set.singleton_nonempty 0, isCompact_singleton, convex_singleton 0, trivial⟩

/-- One position with `ε = 0`: the total is `1`. -/
theorem context_length_limit_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d) (β : ℝ) (_ : 0 < β) (n : ℕ) (_ : 1 ≤ n) (q : Fin n → Vec d) (k : Fin n → Vec d)
      (_ : ∀ i, ‖q i‖ = 1) (_ : ∀ i, ‖k i‖ = 1) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε < 1)
      (_ : (1 - ε) * n ≤ causalTotal β q k), True := by
  refine ⟨2, le_rfl, 1, one_pos, 1, le_rfl, fun _ => EuclideanSpace.single 0 1,
    fun _ => EuclideanSpace.single 0 1, by simp, by simp, 0, le_rfl, one_pos, ?_, trivial⟩
  simp [causalTotal, Fin.card_Iic]

theorem key_biases_nonvacuous : ∃ (_ : ℕ) (β : ℝ) (_ : 0 < β) (_ : ℕ), True := ⟨2, 1, one_pos, 1, trivial⟩

/-! ## Tests of the definitions -/

theorem Vec_holds : Nontrivial (Vec 1) := inferInstance

/-- The space `ℝ^0` has one point. -/
theorem Vec_fails : ¬ Nontrivial (Vec 0) := not_nontrivial _

theorem uniformSphere_holds : uniformSphere 2 Set.univ = 1 := uniformSphere_univ (by norm_num)

theorem uniformSphere_fails : ¬ uniformSphere 2 Set.univ = 0 := by
  rw [uniformSphere_holds]
  exact one_ne_zero

theorem sphereMean_holds :
    Real.exp (-1) ≤ sphereMean 1 (EuclideanSpace.single 0 1 : Vec 2) ∧
      sphereMean 1 (EuclideanSpace.single 0 1 : Vec 2) ≤ Real.exp 1 :=
  sphereMean_mem (by norm_num) zero_le_one (by simp)

theorem sphereMean_fails : ¬ sphereMean 1 (EuclideanSpace.single 0 1 : Vec 2) ≤ 0 :=
  not_le.2 ((Real.exp_pos _).trans_le sphereMean_holds.1)

theorem Phi_holds : Phi 2 0 = 1 := Phi_zero (by norm_num)

theorem Phi_fails : ¬ Real.exp 1 < Phi 2 1 := not_lt.2 (Phi_mem (by norm_num) zero_le_one).2

theorem capacityConst_holds : capacityConst 2 0 = 1 := capacityConst_zero (by norm_num)

theorem capacityConst_fails : ¬ capacityConst 2 1 < 1 :=
  not_lt.2 (one_le_capacityConst (by norm_num) zero_le_one)

theorem additiveConst_holds : additiveConst 2 0 = 3 / 2 := by
  norm_num [additiveConst, capacityConst_holds]

theorem additiveConst_fails : ¬ additiveConst 2 0 = 1 := by
  rw [additiveConst_holds]
  norm_num

/-- Two opposite unit keys, each equal to its query, with `β = 1`. -/
theorem causalTotal_holds :
    causalTotal 1 ![(EuclideanSpace.single 0 1 : Vec 2), -EuclideanSpace.single 0 1]
        ![(EuclideanSpace.single 0 1 : Vec 2), -EuclideanSpace.single 0 1] =
      1 + Real.exp 1 / (Real.exp (-1) + Real.exp 1) := by
  have h0 : (Finset.Iic (0 : Fin 2)) = {0} := by decide
  have h1 : (Finset.Iic (1 : Fin 2)) = Finset.univ := by decide
  simp [causalTotal, h0, h1, Fin.sum_univ_two]

/-- With two equal keys the total is `3/2`, so it is not `2`. -/
theorem causalTotal_fails :
    ¬ causalTotal 0 ![(EuclideanSpace.single 0 1 : Vec 2), EuclideanSpace.single 0 1]
        ![(EuclideanSpace.single 0 1 : Vec 2), EuclideanSpace.single 0 1] = 2 := by
  rw [causalTotal_zero]
  norm_num [harmonic, Finset.sum_range_succ]

/-- Two opposite unit keys, each equal to its query, with `β = 1`. -/
theorem unmaskedTotal_holds :
    unmaskedTotal 1 ![(EuclideanSpace.single 0 1 : Vec 2), -EuclideanSpace.single 0 1]
        ![(EuclideanSpace.single 0 1 : Vec 2), -EuclideanSpace.single 0 1] =
      Real.exp 1 / (Real.exp 1 + Real.exp (-1)) + Real.exp 1 / (Real.exp (-1) + Real.exp 1) := by
  simp [unmaskedTotal, Fin.sum_univ_two]

/-- Without a mask two equal keys share the weight, so the total is `1` and not the causal value `3/2`. -/
theorem unmaskedTotal_fails :
    ¬ unmaskedTotal 0 ![(EuclideanSpace.single 0 1 : Vec 2), EuclideanSpace.single 0 1]
        ![(EuclideanSpace.single 0 1 : Vec 2), EuclideanSpace.single 0 1] = 3 / 2 := by
  rw [unmaskedTotal_zero (by norm_num)]
  norm_num

theorem causalValues_holds : (3 / 2 : ℝ) ∈ causalValues 2 0 2 := by
  rw [causalValues_zero (by norm_num)]
  norm_num [harmonic, Finset.sum_range_succ]

theorem causalValues_fails : ¬ (2 : ℝ) ∈ causalValues 2 0 2 := by
  rw [causalValues_zero (by norm_num)]
  norm_num [harmonic, Finset.sum_range_succ]

theorem tiedValues_holds : (3 / 2 : ℝ) ∈ tiedValues 2 0 2 := by
  rw [tiedValues_zero (by norm_num)]
  norm_num [harmonic, Finset.sum_range_succ]

theorem tiedValues_fails : ¬ (2 : ℝ) ∈ tiedValues 2 0 2 := by
  rw [tiedValues_zero (by norm_num)]
  norm_num [harmonic, Finset.sum_range_succ]

theorem unmaskedValues_holds : (1 : ℝ) ∈ unmaskedValues 2 0 2 := by
  rw [unmaskedValues_zero (by norm_num) (by norm_num)]
  exact Set.mem_singleton _

theorem unmaskedValues_fails : ¬ (2 : ℝ) ∈ unmaskedValues 2 0 2 := by
  rw [unmaskedValues_zero (by norm_num) (by norm_num)]
  norm_num

theorem causalMax_holds : causalMax 2 0 2 = 3 / 2 := by
  rw [causalMax, causalValues_zero (by norm_num), csSup_singleton]
  norm_num [harmonic, Finset.sum_range_succ]

theorem causalMax_fails : ¬ causalMax 2 0 2 = 2 := by
  rw [causalMax_holds]
  norm_num

theorem tiedMax_holds : tiedMax 2 0 2 = 3 / 2 := by
  rw [tiedMax, tiedValues_zero (by norm_num), csSup_singleton]
  norm_num [harmonic, Finset.sum_range_succ]

theorem tiedMax_fails : ¬ tiedMax 2 0 2 = 2 := by
  rw [tiedMax_holds]
  norm_num

theorem unmaskedMax_holds : unmaskedMax 2 0 2 = 1 := by
  rw [unmaskedMax, unmaskedValues_zero (by norm_num) (by norm_num), csSup_singleton]

theorem unmaskedMax_fails : ¬ unmaskedMax 2 0 2 = 3 / 2 := by
  rw [unmaskedMax_holds]
  norm_num

/-- Two equal keys with `β = 0` and the bias `c = log 2`: the weights are `1` and `4 / (2 + 4)`. -/
theorem biasedTotal_holds :
    biasedTotal 0 (Real.log 2) (fun _ : Fin 2 => (0 : Vec 2)) (fun _ => 0) = 5 / 3 := by
  have h0 : (Finset.Iic (0 : Fin 2)) = {0} := by decide
  have h1 : (Finset.Iic (1 : Fin 2)) = Finset.univ := by decide
  have h2 : Real.exp (Real.log 2 * 2) = 4 := by
    rw [mul_two, Real.exp_add, Real.exp_log two_pos]
    norm_num
  norm_num [biasedTotal, h0, h1, Fin.sum_univ_two, h2, Real.exp_log]

theorem biasedTotal_fails :
    ¬ biasedTotal 0 (Real.log 2) (fun _ : Fin 2 => (0 : Vec 2)) (fun _ => 0) = 3 / 2 := by
  rw [biasedTotal_holds]
  norm_num

theorem gaussKernel_holds : gaussKernel 2 (EuclideanSpace.single 0 1 : Vec 2) 0 = Real.exp (-1) := by
  simp [gaussKernel]

theorem gaussKernel_fails : ¬ gaussKernel 2 (EuclideanSpace.single 0 1 : Vec 2) 0 = 1 := by
  rw [gaussKernel_holds]
  simp

/-- Keys `e` and `0`, each equal to its query, with `|e| = 1` and `β = 2`. -/
theorem distTotal_holds :
    distTotal 2 ![(EuclideanSpace.single 0 1 : Vec 2), 0] ![(EuclideanSpace.single 0 1 : Vec 2), 0] =
      1 + 1 / (Real.exp (-1) + 1) := by
  have h0 : (Finset.Iic (0 : Fin 2)) = {0} := by decide
  have h1 : (Finset.Iic (1 : Fin 2)) = Finset.univ := by decide
  simp [distTotal, gaussKernel, h0, h1, Fin.sum_univ_two]

theorem distTotal_fails :
    ¬ distTotal 2 (fun _ : Fin 2 => (0 : Vec 2)) (fun _ => 0) = 2 := by
  rw [distTotal_const]
  norm_num [harmonic, Finset.sum_range_succ]

theorem distValues_holds : (3 / 2 : ℝ) ∈ distValues 1 {(0 : Vec 2)} 2 := by
  rw [distValues_singleton]
  norm_num [harmonic, Finset.sum_range_succ]

theorem distValues_fails : ¬ (2 : ℝ) ∈ distValues 1 {(0 : Vec 2)} 2 := by
  rw [distValues_singleton]
  norm_num [harmonic, Finset.sum_range_succ]

theorem tiedDistValues_holds : (3 / 2 : ℝ) ∈ tiedDistValues 1 {(0 : Vec 2)} 2 := by
  rw [tiedDistValues_singleton]
  norm_num [harmonic, Finset.sum_range_succ]

theorem tiedDistValues_fails : ¬ (2 : ℝ) ∈ tiedDistValues 1 {(0 : Vec 2)} 2 := by
  rw [tiedDistValues_singleton]
  norm_num [harmonic, Finset.sum_range_succ]

theorem distMax_holds : distMax 1 {(0 : Vec 2)} 2 = 3 / 2 := by
  rw [distMax, distValues_singleton, csSup_singleton]
  norm_num [harmonic, Finset.sum_range_succ]

theorem distMax_fails : ¬ distMax 1 {(0 : Vec 2)} 2 = 2 := by
  rw [distMax_holds]
  norm_num

theorem tiedDistMax_holds : tiedDistMax 1 {(0 : Vec 2)} 2 = 3 / 2 := by
  rw [tiedDistMax, tiedDistValues_singleton, csSup_singleton]
  norm_num [harmonic, Finset.sum_range_succ]

theorem tiedDistMax_fails : ¬ tiedDistMax 1 {(0 : Vec 2)} 2 = 2 := by
  rw [tiedDistMax_holds]
  norm_num

theorem energy_holds : energy 1 (Measure.dirac (0 : Vec 2)) = 1 := energy_dirac 1 0

theorem energy_fails : ¬ energy 1 (Measure.dirac (0 : Vec 2)) = 0 := by
  rw [energy_holds]
  exact one_ne_zero

theorem energyValues_holds : (1 : ℝ) ∈ energyValues 1 {(0 : Vec 2)} := by
  rw [energyValues_singleton]
  exact Set.mem_singleton _

theorem energyValues_fails : ¬ (2 : ℝ) ∈ energyValues 1 {(0 : Vec 2)} := by
  rw [energyValues_singleton]
  norm_num

theorem minEnergy_holds : minEnergy 1 {(0 : Vec 2)} = 1 := by
  rw [minEnergy, energyValues_singleton, csInf_singleton]

theorem minEnergy_fails : ¬ minEnergy 1 {(0 : Vec 2)} = 0 := by
  rw [minEnergy_holds]
  exact one_ne_zero

end Sanity

end CausalAttentionLookupCapacityLogLaw
