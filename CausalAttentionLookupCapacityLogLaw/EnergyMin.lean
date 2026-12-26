/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Basic
public import CausalAttentionLookupCapacityLogLaw.Potential
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The energy minimiser on a compact set

Step 3 of the written proof. Let `X` be a nonempty compact subset of `ℝ^d` and `β > 0`. Some Borel probability measure
on `X` has the least energy `E(X)`. Its potential is at least `E(X)` on `X`, and equal to `E(X)` on a subset of `X` of
full measure.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ} {β : ℝ}

attribute [local irreducible] gaussKernel

/-- The energy of a probability measure on the subtype `X`, pushed forward to `ℝ^d`. -/
theorem energy_map (hβ : 0 < β) {X : Set (Vec d)} (ν : ProbabilityMeasure X) :
    energy β ((ν : Measure X).map Subtype.val)
      = ∫ p, gaussKernel β (p.1 : Vec d) (p.2 : Vec d) ∂((ν.prod ν : ProbabilityMeasure (X × X)) : Measure (X × X)) := by
  have hν : IsProbabilityMeasure ((ν : Measure X).map (Subtype.val : X → Vec d)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  rw [energy_eq_prod hβ, Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    integral_map (measurable_subtype_coe.prodMap measurable_subtype_coe).aemeasurable
      continuous_gaussKernel.aestronglyMeasurable]
  rfl

theorem isLeast_minEnergy (hβ : 0 < β) {X : Set (Vec d)} (hX : IsCompact X) (hne : X.Nonempty) :
    IsLeast (energyValues β X) (minEnergy β X) := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  obtain ⟨x, hx⟩ := hne
  have : Nonempty (ProbabilityMeasure X) := ⟨⟨Measure.dirac ⟨x, hx⟩, inferInstance⟩⟩
  let g : BoundedContinuousFunction (X × X) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => gaussKernel β (p.1 : Vec d) (p.2 : Vec d),
      continuous_gaussKernel.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hc : Continuous fun ν : ProbabilityMeasure X =>
      ∫ p, g p ∂((ν.prod ν : ProbabilityMeasure (X × X)) : Measure (X × X)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have h1 : energyValues β X = (fun ν : ProbabilityMeasure X =>
      ∫ p, g p ∂((ν.prod ν : ProbabilityMeasure (X × X)) : Measure (X × X))) '' Set.univ := by
    ext e
    constructor
    · rintro ⟨μ, hμ, h0, rfl⟩
      have h2 : (μ.comap (Subtype.val : X → Vec d)).map Subtype.val = μ := by
        rw [map_comap_subtype_coe hX.measurableSet]
        exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h0)
      have h3 : IsProbabilityMeasure (μ.comap (Subtype.val : X → Vec d)) := by
        constructor
        rw [← Set.preimage_univ (f := (Subtype.val : X → Vec d)),
          ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, h2, measure_univ]
      refine ⟨⟨_, h3⟩, Set.mem_univ _, ?_⟩
      have h4 := energy_map hβ (⟨_, h3⟩ : ProbabilityMeasure X)
      change _ = energy β μ
      conv_rhs => rw [← h2]
      exact h4.symm
    · rintro ⟨ν, -, rfl⟩
      refine ⟨(ν : Measure X).map Subtype.val, (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance,
        ?_, (energy_map hβ ν).symm⟩
      rw [Measure.map_apply measurable_subtype_coe hX.measurableSet.compl]
      simp
  rw [minEnergy, h1]
  exact (isCompact_univ.image hc).isLeast_sInf (Set.univ_nonempty.image _)

/-- The energy along the segment from `μ` to a point mass, for the first variation. -/
theorem energy_segment (hβ : 0 < β) (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (y : Vec d) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) :
    energy β (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac y)
      = (1 - t) ^ 2 * energy β μ + 2 * t * (1 - t) * potential β μ y + t ^ 2 := by
  have h2 : ∀ (f : Vec d → ℝ), Integrable f μ →
      ∫ x, f x ∂(ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac y) = (1 - t) * ∫ x, f x ∂μ + t * f y := by
    intro f hf
    have h3 : Integrable f (Measure.dirac y) := integrable_dirac (by simp)
    rw [integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top) (h3.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]
  unfold energy
  simp only [fun x => h2 _ (integrable_gaussKernel hβ x)]
  have h4 : Integrable (fun x => ∫ z, gaussKernel β x z ∂μ) μ := integrable_potential hβ
  have h5 : Integrable (fun x => gaussKernel β x y) μ := by
    simpa only [gaussKernel_comm y] using integrable_gaussKernel (μ := μ) hβ y
  have h6 : ∫ x, gaussKernel β x y ∂μ = potential β μ y := by
    simp only [potential, gaussKernel_comm y]
  have h9 : Integrable (fun x => (1 - t) * ∫ z, gaussKernel β x z ∂μ + t * gaussKernel β x y) μ :=
    (h4.const_mul (1 - t)).add (h5.const_mul t)
  rw [h2 _ h9]
  have h7 : ∫ x, ((1 - t) * ∫ z, gaussKernel β x z ∂μ + t * gaussKernel β x y) ∂μ
      = (1 - t) * ∫ x, ∫ z, gaussKernel β x z ∂μ ∂μ + t * potential β μ y := by
    rw [integral_add (h4.const_mul (1 - t)) (h5.const_mul t), integral_const_mul, integral_const_mul, h6]
  rw [h7, gaussKernel_self]
  have h8 : ∫ z, gaussKernel β y z ∂μ = potential β μ y := rfl
  rw [h8]
  ring

theorem exists_minimizer (hβ : 0 < β) {X : Set (Vec d)} (hX : IsCompact X) (hne : X.Nonempty) :
    ∃ μ : Measure (Vec d), IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ energy β μ = minEnergy β X ∧
      (∀ x ∈ X, minEnergy β X ≤ potential β μ x) ∧
      μ {x | x ∈ X ∧ potential β μ x = minEnergy β X}ᶜ = 0 := by
  obtain ⟨⟨μ, hμ, h0, hE⟩, hmin⟩ := isLeast_minEnergy hβ hX hne
  have hU : ∀ x ∈ X, minEnergy β X ≤ potential β μ x := by
    intro y hy
    by_contra! hlt
    set E := minEnergy β X
    set U := potential β μ y
    have hU0 : 0 < U := (potential_mem hβ y).1
    have hE1 : E ≤ 1 := hE ▸ (energy_mem hβ).2
    have ht0 : 0 ≤ (E - U) / 2 := by linarith
    have ht1 : (E - U) / 2 ≤ 1 := by linarith
    have h1 : IsProbabilityMeasure
        (ENNReal.ofReal (1 - (E - U) / 2) • μ + ENNReal.ofReal ((E - U) / 2) • Measure.dirac y) := by
      constructor
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) ht0]
      simp
    have h2 := hmin ⟨_, h1, by simp [h0, hy], rfl⟩
    rw [energy_segment hβ μ y ht0 ht1, ← hE] at h2
    have h3 : 0 < E - U := by linarith
    change E ≤ (1 - (E - U) / 2) ^ 2 * E + 2 * ((E - U) / 2) * (1 - (E - U) / 2) * U + ((E - U) / 2) ^ 2 at h2
    nlinarith [mul_pos h3 h3, mul_nonneg (sq_nonneg (E - U)) hU0.le, mul_nonneg h3.le (sub_nonneg.2 hE1),
      mul_nonneg (mul_pos h3 h3).le (sub_nonneg.2 hE1), mul_nonneg (mul_pos h3 h3).le (sub_nonneg.2 hlt.le)]
  refine ⟨μ, hμ, h0, hE.symm, hU, ?_⟩
  have h1 : ∀ᵐ x ∂μ, x ∈ X := by
    rw [ae_iff]
    exact h0
  have h2 : 0 ≤ᵐ[μ] fun x => potential β μ x - minEnergy β X := by
    filter_upwards [h1] with x hx
    exact sub_nonneg.2 (hU x hx)
  have h3 : ∫ x, (potential β μ x - minEnergy β X) ∂μ = 0 := by
    rw [integral_sub (integrable_potential hβ) (integrable_const _), ← energy_eq, ← hE]
    simp
  have h4 := (integral_eq_zero_iff_of_nonneg_ae h2 ((integrable_potential hβ).sub (integrable_const _))).1 h3
  have h5 : ∀ᵐ x ∂μ, x ∈ X ∧ potential β μ x = minEnergy β X := by
    filter_upwards [h1, h4] with x hx h
    exact ⟨hx, sub_eq_zero.1 h⟩
  rw [ae_iff] at h5
  exact h5

end CausalAttentionLookupCapacityLogLaw
