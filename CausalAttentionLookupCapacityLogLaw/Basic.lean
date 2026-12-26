/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# First facts about the definitions

The uniform measure on the sphere of `ℝ^d` is a probability measure for `d ≥ 1`. For `d ≥ 1` and `β ≥ 0` the
average of `e^{β⟨x, y⟩}` lies in `[e^{-β}, e^β]` for unit vectors `x`, and so does `Φ_d(β)`. At `β = 0`, and for
sets with a single point, all causally masked totals are harmonic numbers, so the largest totals can be
evaluated there. The energy of a probability measure on a single point is `1`.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalAttentionLookupCapacityLogLaw

/-! ## The uniform measure -/

theorem uniformSphere_univ {d : ℕ} (hd : 1 ≤ d) : uniformSphere d Set.univ = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : (volume : Measure (Vec d)).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

theorem isProbabilityMeasure_uniformSphere {d : ℕ} (hd : 1 ≤ d) : IsProbabilityMeasure (uniformSphere d) :=
  ⟨uniformSphere_univ hd⟩

theorem integrable_of_continuous {d : ℕ} (hd : 1 ≤ d) {f : Metric.sphere (0 : Vec d) 1 → ℝ}
    (hf : Continuous f) : Integrable f (uniformSphere d) := by
  have := isProbabilityMeasure_uniformSphere hd
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem abs_inner_le_one {d : ℕ} {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |inner ℝ x y| ≤ 1 := by
  simpa [hx, hy] using abs_real_inner_le_norm x y

/-- For `β ≥ 0`; used to bound `Φ_d` from both sides. -/
theorem sphereMean_mem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) {x : Vec d} (hx : ‖x‖ = 1) :
    Real.exp (-β) ≤ sphereMean β x ∧ sphereMean β x ≤ Real.exp β := by
  have := isProbabilityMeasure_uniformSphere hd
  have hi : Integrable (fun y : Metric.sphere (0 : Vec d) 1 => Real.exp (β * inner ℝ x (y : Vec d)))
      (uniformSphere d) := integrable_of_continuous hd (by fun_prop)
  have hb : ∀ y : Metric.sphere (0 : Vec d) 1, |inner ℝ x (y : Vec d)| ≤ 1 := fun y =>
    abs_inner_le_one hx (by simp)
  constructor
  · have := integral_mono (integrable_const (Real.exp (-β))) hi fun y =>
      Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hb y)).1] : -β ≤ β * inner ℝ x (y : Vec d))
    simpa [sphereMean] using this
  · have := integral_mono hi (integrable_const (Real.exp β)) fun y =>
      Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hb y)).2] : β * inner ℝ x (y : Vec d) ≤ β)
    simpa [sphereMean] using this

theorem continuous_sphereMean {d : ℕ} (hd : 1 ≤ d) (β : ℝ) :
    Continuous fun x : Metric.sphere (0 : Vec d) 1 => sphereMean β (x : Vec d) := by
  have := isProbabilityMeasure_uniformSphere hd
  refine continuous_of_dominated (bound := fun _ => Real.exp |β|) (fun x => ?_) (fun x => ?_)
    (integrable_const _) ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    nlinarith [abs_inner_le_one (x := (x : Vec d)) (y := (y : Vec d)) (by simp) (by simp), abs_nonneg β]
  · exact Eventually.of_forall fun y => by fun_prop

theorem Phi_mem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β) ≤ Phi d β ∧ Phi d β ≤ Real.exp β := by
  have := isProbabilityMeasure_uniformSphere hd
  have hi := integrable_of_continuous hd (continuous_sphereMean hd β)
  constructor
  · have := integral_mono (integrable_const (Real.exp (-β))) hi fun x =>
      (sphereMean_mem hd hβ (x := (x : Vec d)) (by simp)).1
    simpa [Phi] using this
  · have := integral_mono hi (integrable_const (Real.exp β)) fun x =>
      (sphereMean_mem hd hβ (x := (x : Vec d)) (by simp)).2
    simpa [Phi] using this

theorem Phi_zero {d : ℕ} (hd : 1 ≤ d) : Phi d 0 = 1 := by
  have h := Phi_mem hd le_rfl
  simp only [neg_zero, Real.exp_zero] at h
  exact le_antisymm h.2 h.1

theorem capacityConst_zero {d : ℕ} (hd : 1 ≤ d) : capacityConst d 0 = 1 := by
  simp [capacityConst, Phi_zero hd]

theorem one_le_capacityConst {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) : 1 ≤ capacityConst d β := by
  have h := Phi_mem hd hβ
  rw [capacityConst, le_div_iff₀ ((Real.exp_pos _).trans_le h.1), one_mul]
  exact h.2

/-! ## The case `β = 0` -/

theorem causalTotal_zero {d n : ℕ} (q k : Fin n → Vec d) : causalTotal 0 q k = harmonic n := by
  simp [causalTotal, harmonic, Fin.card_Iic, Finset.sum_range]

theorem unmaskedTotal_zero {d n : ℕ} (hn : 1 ≤ n) (q k : Fin n → Vec d) : unmaskedTotal 0 q k = 1 := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [unmaskedTotal, h]

theorem exists_unit {d : ℕ} (hd : 1 ≤ d) : ∃ x : Vec d, ‖x‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩

theorem causalValues_zero {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : causalValues d 0 n = {(harmonic n : ℝ)} := by
  obtain ⟨x, hx⟩ := exists_unit hd
  ext t
  simp only [causalValues, causalTotal_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨fun _ => x, fun _ => x, fun _ => hx, fun _ => hx, h⟩⟩

theorem tiedValues_zero {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : tiedValues d 0 n = {(harmonic n : ℝ)} := by
  obtain ⟨x, hx⟩ := exists_unit hd
  ext t
  simp only [tiedValues, causalTotal_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun _ => x, fun _ => hx, h⟩⟩

theorem unmaskedValues_zero {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) : unmaskedValues d 0 n = {1} := by
  obtain ⟨x, hx⟩ := exists_unit hd
  ext t
  simp only [unmaskedValues, unmaskedTotal_zero hn, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨fun _ => x, fun _ => x, fun _ => hx, fun _ => hx, h⟩⟩

/-! ## A set with one point -/

theorem gaussKernel_self {d : ℕ} (β : ℝ) (x : Vec d) : gaussKernel β x x = 1 := by
  simp [gaussKernel]

theorem distTotal_const {d n : ℕ} (β : ℝ) (x : Vec d) :
    distTotal β (fun _ : Fin n => x) (fun _ => x) = harmonic n := by
  simp [distTotal, gaussKernel_self, harmonic, Fin.card_Iic, Finset.sum_range]

theorem distValues_singleton {d : ℕ} (β : ℝ) (x : Vec d) (n : ℕ) :
    distValues β {x} n = {(harmonic n : ℝ)} := by
  ext t
  simp only [distValues, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, k, hq, hk, rfl⟩
    obtain rfl : q = fun _ => x := funext hq
    obtain rfl : k = fun _ => x := funext hk
    exact distTotal_const β x
  · rintro rfl
    exact ⟨fun _ => x, fun _ => x, fun _ => rfl, fun _ => rfl, (distTotal_const β x).symm⟩

theorem tiedDistValues_singleton {d : ℕ} (β : ℝ) (x : Vec d) (n : ℕ) :
    tiedDistValues β {x} n = {(harmonic n : ℝ)} := by
  ext t
  simp only [tiedDistValues, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain rfl : k = fun _ => x := funext hk
    exact distTotal_const β x
  · rintro rfl
    exact ⟨fun _ => x, fun _ => rfl, (distTotal_const β x).symm⟩

theorem energy_dirac {d : ℕ} (β : ℝ) (x : Vec d) : energy β (Measure.dirac x) = 1 := by
  simp [energy, gaussKernel_self]

theorem energyValues_singleton {d : ℕ} (β : ℝ) (x : Vec d) : energyValues β {x} = {1} := by
  ext e
  simp only [energyValues, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨μ, hμ, h0, rfl⟩
    have hae : ∀ᵐ y ∂μ, y = x := by
      rw [ae_iff]
      exact h0
    have h1 : ∀ᵐ y ∂μ, (∫ z, gaussKernel β y z ∂μ) = 1 := by
      filter_upwards [hae] with y hy
      have h2 : ∀ᵐ z ∂μ, gaussKernel β y z = 1 := by
        filter_upwards [hae] with z hz
        rw [hy, hz, gaussKernel_self]
      rw [integral_congr_ae h2]
      simp
    rw [energy, integral_congr_ae h1]
    simp
  · rintro rfl
    exact ⟨Measure.dirac x, inferInstance, by simp, (energy_dirac β x).symm⟩

end CausalAttentionLookupCapacityLogLaw
