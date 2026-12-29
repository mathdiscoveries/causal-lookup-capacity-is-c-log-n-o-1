/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Gauss
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Moments of a random direction

The direction `x / ‖x‖` of a vector `x` with Gaussian weight `exp (-‖x‖² / 2)` on `ℝ^d` is uniform on the unit
sphere for `d ≥ 1`. This file proves, for `d ≥ 1`, a recursion for the moments of its inner product with a fixed unit
vector. It gives the power series of `Φ_d`, which the example with `d = 2` uses. The only
invariance used is `integral_dir_eq`.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ}

/-- The measure on `ℝ^d` with density `exp (-‖x‖² / 2)`. It is not normalised. -/
noncomputable def gaussW (d : ℕ) : Measure (Vec d) :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-(1 / 2) * ‖x‖ ^ 2))

theorem integral_gaussW (f : Vec d → ℝ) :
    ∫ x, f x ∂gaussW d = ∫ x : Vec d, Real.exp (-(1 / 2) * ‖x‖ ^ 2) * f x := by
  rw [gaussW, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

theorem integrable_gaussW {f : Vec d → ℝ}
    (h : Integrable fun x : Vec d => Real.exp (-(1 / 2) * ‖x‖ ^ 2) * f x) : Integrable f (gaussW d) := by
  rw [gaussW, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

instance : IsFiniteMeasure (gaussW d) := by
  have h := (integrable_gauss (d := d) (b := 1 / 2) (by norm_num) 0).2
  simp only [inner_zero_left, add_zero] at h
  exact isFiniteMeasure_withDensity_ofReal h

/-! ## Moments of an inner product -/

theorem integrable_exp_inner (w : Vec d) (t : ℝ) :
    Integrable (fun x => Real.exp (t * inner ℝ w x)) (gaussW d) := by
  refine integrable_gaussW ?_
  refine (integrable_gauss (b := 1 / 2) (by norm_num) (t • w)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.exp_add, real_inner_smul_left]

theorem integral_exp_inner {w : Vec d} (hw : ‖w‖ = 1) (t : ℝ) :
    ∫ x, Real.exp (t * inner ℝ w x) ∂gaussW d
      = (Real.pi / (1 / 2)) ^ ((d : ℝ) / 2) * Real.exp (t ^ 2 / 2) := by
  rw [integral_gaussW]
  have h := integral_gauss (b := 1 / 2) (by norm_num) (t • w)
  simp only [Real.exp_add, real_inner_smul_left, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs] at h
  rw [h]
  norm_num

/-- Differentiation under the integral sign for exponential moments. -/
theorem hasDerivAt_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ t ∈ U, Integrable (fun ω => Real.exp (t * X ω)) μ) (k : ℕ) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun t => ∫ ω, X ω ^ k * Real.exp (t * X ω) ∂μ)
      (∫ ω, X ω ^ (k + 1) * Real.exp (t * X ω) ∂μ) t :=
  ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_real
    (interior_maximal (show U ⊆ ProbabilityTheory.integrableExpSet X μ from h) hU ht) k

/-- Integration by parts for one Gaussian coordinate, obtained by differentiating the exponential moment. -/
theorem gauss_moment_recursion {w : Vec d} (hw : ‖w‖ = 1) (k : ℕ) (t : ℝ) :
    ∫ x, inner ℝ w x ^ (k + 2) * Real.exp (t * inner ℝ w x) ∂gaussW d
      = t * ∫ x, inner ℝ w x ^ (k + 1) * Real.exp (t * inner ℝ w x) ∂gaussW d
        + (k + 1) * ∫ x, inner ℝ w x ^ k * Real.exp (t * inner ℝ w x) ∂gaussW d := by
  have hd := fun (k : ℕ) (t : ℝ) => hasDerivAt_moment (μ := gaussW d) (X := fun x => inner ℝ w x) isOpen_univ
    (fun t _ => integrable_exp_inner w t) k (Set.mem_univ t)
  have h1 : ∀ t : ℝ, ∫ x, inner ℝ w x ^ 1 * Real.exp (t * inner ℝ w x) ∂gaussW d
      = t * ∫ x, inner ℝ w x ^ 0 * Real.exp (t * inner ℝ w x) ∂gaussW d := by
    intro t
    have h2 := hd 0 t
    simp only [pow_zero, one_mul, zero_add] at h2 ⊢
    simp_rw [integral_exp_inner hw] at h2 ⊢
    have h3 : HasDerivAt (fun t : ℝ => (Real.pi / (1 / 2)) ^ ((d : ℝ) / 2) * Real.exp (t ^ 2 / 2))
        ((Real.pi / (1 / 2)) ^ ((d : ℝ) / 2) * (Real.exp (t ^ 2 / 2) * t)) t := by
      have h4 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2
        convert this using 1
        simp
      exact (h4.exp).const_mul _
    rw [h2.unique h3]
    ring
  induction k generalizing t with
  | zero =>
    have h2 := hd 1 t
    have h3 := ((hasDerivAt_id t).mul (hd 0 t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => h1 t)
    have := h2.unique h3
    simp only [Nat.reduceAdd, zero_add, id_eq] at this ⊢
    rw [this]
    push_cast
    ring
  | succ k ih =>
    have h2 := hd (k + 2) t
    have h3 := (((hasDerivAt_id t).mul (hd (k + 1) t)).add ((hd k t).const_mul ((k : ℝ) + 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ih t)
    have := h2.unique h3
    simp only [id_eq] at this
    rw [show k + 1 + 2 = k + 2 + 1 by ring, this, show k + 1 + 1 = k + 2 by ring]
    push_cast
    ring

theorem inner_moment_succ {w : Vec d} (hw : ‖w‖ = 1) (q : ℕ) :
    ∫ x, inner ℝ w x ^ (2 * (q + 1)) ∂gaussW d = (2 * q + 1) * ∫ x, inner ℝ w x ^ (2 * q) ∂gaussW d := by
  have h := gauss_moment_recursion hw (2 * q) 0
  simp only [zero_mul, Real.exp_zero, mul_one, zero_add] at h
  rw [show 2 * (q + 1) = 2 * q + 2 by ring, h]
  push_cast
  ring

/-! ## Moments of the norm -/

theorem integrable_exp_norm_sq {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x => Real.exp (t * ‖x‖ ^ 2)) (gaussW d) := by
  refine integrable_gaussW ?_
  refine (integrable_gauss (b := 1 / 2 - t) (by linarith) (0 : Vec d)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [← Real.exp_add, inner_zero_left]
  ring_nf

theorem integral_exp_norm_sq {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * ‖x‖ ^ 2) ∂gaussW d = Real.pi ^ ((d : ℝ) / 2) * (1 / 2 - t) ^ (-((d : ℝ) / 2)) := by
  have h0 : 0 < 1 / 2 - t := by linarith
  rw [integral_gaussW]
  have h := integral_gauss (b := 1 / 2 - t) h0 (0 : Vec d)
  simp only [inner_zero_left, add_zero, norm_zero] at h
  rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, ← Real.div_rpow Real.pi_pos.le h0.le]
  have h2 : ∀ x : Vec d, Real.exp (-(1 / 2) * ‖x‖ ^ 2) * Real.exp (t * ‖x‖ ^ 2)
      = Real.exp (-(1 / 2 - t) * ‖x‖ ^ 2) := by
    intro x
    rw [← Real.exp_add]
    ring_nf
  simp_rw [h2]
  rw [h]
  simp

/-- The radial counterpart of `gauss_moment_recursion`. -/
theorem norm_moment_recursion (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    (1 - 2 * t) * ∫ x, (‖x‖ ^ 2) ^ (k + 1) * Real.exp (t * ‖x‖ ^ 2) ∂gaussW d
      = (d + 2 * k) * ∫ x, (‖x‖ ^ 2) ^ k * Real.exp (t * ‖x‖ ^ 2) ∂gaussW d := by
  have hd := fun (k : ℕ) (t : ℝ) (ht : t < 1 / 2) => hasDerivAt_moment (μ := gaussW d) (X := fun x => ‖x‖ ^ 2)
    isOpen_Iio (fun t ht => integrable_exp_norm_sq (d := d) (t := t) ht) k (t := t) (Set.mem_Iio.2 ht)
  induction k generalizing t with
  | zero =>
    have h2 := hd 0 t ht
    simp only [pow_zero, one_mul, zero_add] at h2 ⊢
    have h0 : 0 < 1 / 2 - t := by linarith
    have h3 : HasDerivAt (fun t : ℝ => Real.pi ^ ((d : ℝ) / 2) * (1 / 2 - t) ^ (-((d : ℝ) / 2)))
        (Real.pi ^ ((d : ℝ) / 2) * (-1 * (-((d : ℝ) / 2)) * (1 / 2 - t) ^ (-((d : ℝ) / 2) - 1))) t := by
      have h4 : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1) t := (hasDerivAt_id t).const_sub _
      exact (h4.rpow_const (Or.inl h0.ne')).const_mul _
    have h5 := h3.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht)
      fun t ht => integral_exp_norm_sq (d := d) (Set.mem_Iio.1 ht))
    rw [h2.unique h5, integral_exp_norm_sq ht, Real.rpow_sub_one h0.ne',
      show 1 - 2 * t = 2 * (1 / 2 - t) by ring]
    generalize 1 / 2 - t = q at h0
    push_cast
    field_simp
    ring
  | succ k ih =>
    have h2 := hd (k + 1) t ht
    have h4 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-(2 * 1)) t := ((hasDerivAt_id t).const_mul 2).const_sub _
    have h3 := (h4.mul h2).congr_of_eventuallyEq (f₁ := fun t => (d + 2 * k) *
        ∫ x : Vec d, (‖x‖ ^ 2) ^ k * Real.exp (t * ‖x‖ ^ 2) ∂gaussW d)
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun t ht => (ih (Set.mem_Iio.1 ht)).symm)
    have h5 := h3.unique ((hd k t ht).const_mul ((d : ℝ) + 2 * k))
    push_cast
    linear_combination h5

theorem norm_moment_succ (q : ℕ) :
    ∫ x, ‖x‖ ^ (2 * (q + 1)) ∂gaussW d = (d + 2 * q) * ∫ x, ‖x‖ ^ (2 * q) ∂gaussW d := by
  have h := norm_moment_recursion (d := d) q (t := 0) (by norm_num)
  simp only [zero_mul, Real.exp_zero, mul_one, mul_zero, sub_zero, one_mul, ← pow_mul] at h
  exact h

theorem integrable_norm_pow (q : ℕ) : Integrable (fun x => ‖x‖ ^ (2 * q)) (gaussW d) := by
  have h := ProbabilityTheory.integrable_pow_of_mem_interior_integrableExpSet (μ := gaussW d)
    (X := fun x : Vec d => ‖x‖ ^ 2) (interior_maximal (show Set.Iio (1 / 2 : ℝ) ⊆ _ from
      fun t ht => integrable_exp_norm_sq (Set.mem_Iio.1 ht)) isOpen_Iio (Set.mem_Iio.2 (by norm_num))) q
  simpa only [← pow_mul] using h

/-- The total mass of `gaussW d`. -/
noncomputable def gaussMass (d : ℕ) : ℝ := ∫ _, (1 : ℝ) ∂gaussW d

theorem gaussMass_pos : 0 < gaussMass d := by
  have h := integral_exp_norm_sq (d := d) (t := 0) (by norm_num)
  simp only [zero_mul, Real.exp_zero, sub_zero] at h
  rw [gaussMass, h]
  positivity

theorem norm_moment_pos (hd : 1 ≤ d) (q : ℕ) : 0 < ∫ x, ‖x‖ ^ (2 * q) ∂gaussW d := by
  induction q with
  | zero => simpa [gaussMass] using gaussMass_pos (d := d)
  | succ q ih =>
    rw [norm_moment_succ]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity

/-! ## The random direction -/

/-- The direction of `x`, with the value `e` at `x = 0`. -/
noncomputable def dir (e x : Vec d) : Vec d := open Classical in if x = 0 then e else ‖x‖⁻¹ • x

theorem norm_dir {e : Vec d} (he : ‖e‖ = 1) (x : Vec d) : ‖dir e x‖ = 1 := by
  unfold dir
  split_ifs with h
  · exact he
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem norm_smul_dir (e x : Vec d) : ‖x‖ • dir e x = x := by
  unfold dir
  split_ifs with h
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem measurable_dir (e : Vec d) : Measurable (dir e) := by
  unfold dir
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- Rotation invariance of the random direction, through the reflection that exchanges the two vectors of equal norm. -/
theorem integral_dir_eq (hd : 1 ≤ d) (e : Vec d) {v w : Vec d} (h : ‖v‖ = ‖w‖) (f : ℝ → ℝ) :
    ∫ y, f (inner ℝ v (dir e y)) ∂gaussW d = ∫ y, f (inner ℝ w (dir e y)) ∂gaussW d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set ρ : Vec d ≃ₗᵢ[ℝ] Vec d := (Submodule.span ℝ {v - w})ᗮ.reflection with hρ
  have h1 : ρ v = w := Submodule.reflection_sub h
  rw [integral_gaussW, integral_gaussW, ← ρ.measurePreserving.integral_comp ρ.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ y : Vec d, y ≠ 0 := Measure.ae_ne volume 0
  filter_upwards [h2] with y hy
  have h3 : dir e (ρ y) = ρ (dir e y) := by
    have : ρ y ≠ 0 := by simpa using hy
    rw [dir, dir, ite_eq_right this, ite_eq_right hy, ρ.norm_map, map_smul]
  have h4 : inner ℝ v (ρ (dir e y)) = inner ℝ w (dir e y) := by
    rw [← h1, ← ρ.inner_map_map (ρ v) (dir e y), hρ, Submodule.reflection_reflection]
  rw [ρ.norm_map, h3, h4]

/-- The integral of `⟨v, dir e x⟩^k` over `x` against `gaussW d`, which is not normalised. -/
noncomputable def dirMoment (e v : Vec d) (k : ℕ) : ℝ := ∫ y, inner ℝ v (dir e y) ^ k ∂gaussW d

theorem abs_inner_dir_le {e : Vec d} (he : ‖e‖ = 1) (v y : Vec d) : |inner ℝ v (dir e y)| ≤ ‖v‖ := by
  simpa [norm_dir he] using abs_real_inner_le_norm v (dir e y)

theorem dirMoment_odd (hd : 1 ≤ d) (e v : Vec d) (q : ℕ) : dirMoment e v (2 * q + 1) = 0 := by
  have h := integral_dir_eq hd e (v := v) (w := -v) (by simp) (fun t => t ^ (2 * q + 1))
  simp only [inner_neg_left, Odd.neg_pow ⟨q, rfl⟩, integral_neg] at h
  unfold dirMoment
  linarith

/-- Fubini for a Gaussian vector and an independent direction. -/
theorem dirMoment_mul_norm_moment (hd : 1 ≤ d) {e v : Vec d} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (q : ℕ) :
    dirMoment e v (2 * q) * ∫ x, ‖x‖ ^ (2 * q) ∂gaussW d
      = ∫ y, ∫ x, inner ℝ (dir e y) x ^ (2 * q) ∂gaussW d ∂gaussW d := by
  have hint : Integrable (Function.uncurry fun y x : Vec d => inner ℝ (dir e y) x ^ (2 * q))
      ((gaussW d).prod (gaussW d)) := by
    refine Integrable.mono' ((integrable_norm_pow (d := d) q).comp_snd (gaussW d)) ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have := measurable_dir e
      refine Measurable.aestronglyMeasurable ?_
      unfold Function.uncurry
      fun_prop
    · simp only [Function.uncurry, norm_pow, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
      simpa [norm_dir he] using abs_real_inner_le_norm (dir e p.1) p.2
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 : ∀ y, inner ℝ (dir e y) x ^ (2 * q) = ‖x‖ ^ (2 * q) * inner ℝ (dir e x) (dir e y) ^ (2 * q) := by
    intro y
    rw [← mul_pow, ← real_inner_smul_left, norm_smul_dir, real_inner_comm]
  simp only [h1]
  rw [integral_const_mul, integral_dir_eq hd e (v := dir e x) (w := v) (by rw [norm_dir he, hv]) (fun t => t ^ (2 * q)),
    dirMoment]
  ring

/-- Gives the coefficients of the power series of `Φ_d`. -/
theorem dirMoment_recursion (hd : 1 ≤ d) {e v : Vec d} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (k : ℕ) :
    (d + k) * dirMoment e v (k + 2) = (k + 1) * dirMoment e v k := by
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · have h1 := dirMoment_mul_norm_moment hd he hv q
    have h2 := dirMoment_mul_norm_moment hd he hv (q + 1)
    simp_rw [inner_moment_succ (norm_dir he _)] at h2
    rw [integral_const_mul, ← h1, norm_moment_succ] at h2
    have h3 := norm_moment_pos hd q
    refine mul_right_cancel₀ h3.ne' ?_
    rw [show 2 * q + 2 = 2 * (q + 1) by ring]
    push_cast
    linear_combination h2
  · rw [dirMoment_odd hd, show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by ring, dirMoment_odd hd]
    ring

end CausalAttentionLookupCapacityLogLaw
