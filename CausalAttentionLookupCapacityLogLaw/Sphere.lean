/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.SphereLaw
public import CausalAttentionLookupCapacityLogLaw.Greedy
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The sphere: Step 2, and the bounds for unit keys

Let `d ≥ 1`, `β > 0`, and let the keys be unit vectors. The uniform measure on the sphere has the potential `1/C` at
every unit vector. A query `q` with `|q| ≤ 1` is replaced by `p = q + s k` with `s ≥ 0` and `|p + k| = 2`, where `k` is
its own key. This does not lower its weight on `k`, and the midpoint of `p` and `k` is a unit vector. The file proves the
upper bound `C log n + 1 + C(2β + d/4)` for `n ≥ 1` positions under the causal mask, the upper bound `C` without a mask,
and the lower bounds from greedy keys.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory

variable {d : ℕ} {β : ℝ}

/-- The uniform probability measure on the unit sphere, as a measure on `ℝ^d`, for `d ≥ 1`. -/
noncomputable def sphereLaw (d : ℕ) : Measure (Vec d) := (uniformSphere d).map Subtype.val

theorem isProbabilityMeasure_sphereLaw (hd : 1 ≤ d) : IsProbabilityMeasure (sphereLaw d) := by
  have := isProbabilityMeasure_uniformSphere hd
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance

theorem integral_sphereLaw (f : Vec d → ℝ) :
    ∫ x, f x ∂sphereLaw d = ∫ y : Metric.sphere (0 : Vec d) 1, f y ∂uniformSphere d :=
  (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).integral_map f

theorem sphereLaw_compl (d : ℕ) : sphereLaw d {x : Vec d | ‖x‖ = 1}ᶜ = 0 := by
  have h : MeasurableSet {x : Vec d | ‖x‖ = 1}ᶜ := (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  rw [sphereLaw, Measure.map_apply measurable_subtype_coe h]
  simp

/-- Scores `β⟨p, k⟩` and `-(β/2)|p - k|²` differ by a term that does not depend on the unit key `k`. -/
theorem gaussKernel_unit (p : Vec d) {k : Vec d} (hk : ‖k‖ = 1) :
    gaussKernel β p k = Real.exp (-(β / 2) * (‖p‖ ^ 2 + 1)) * Real.exp (β * inner ℝ p k) := by
  rw [gaussKernel, ← Real.exp_add, norm_sub_sq_real, hk]
  ring_nf

theorem ratio_unit {ι : Type*} (p : Vec d) {k : ι → Vec d} (hk : ∀ i, ‖k i‖ = 1) (J : Finset ι) (i : ι) :
    gaussKernel β p (k i) / ∑ j ∈ J, gaussKernel β p (k j)
      = Real.exp (β * inner ℝ p (k i)) / ∑ j ∈ J, Real.exp (β * inner ℝ p (k j)) := by
  simp only [gaussKernel_unit p (hk _), ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Equation (2.1) of the written proof. -/
theorem potential_sphereLaw (hd : 1 ≤ d) {x : Vec d} (hx : ‖x‖ = 1) :
    potential β (sphereLaw d) x = 1 / capacityConst d β := by
  rw [potential, integral_sphereLaw]
  have h : ∀ y : Metric.sphere (0 : Vec d) 1, gaussKernel β x (y : Vec d)
      = Real.exp (-β) * Real.exp (β * inner ℝ x (y : Vec d)) := fun y => by
    rw [gaussKernel_unit x (by simp), hx]
    ring_nf
  simp only [h]
  rw [integral_const_mul]
  change Real.exp (-β) * sphereMean β x = _
  rw [sphereMean_eq_Phi hd β hx, capacityConst, Real.exp_neg, one_div_div]
  ring

theorem energy_sphereLaw (hd : 1 ≤ d) : energy β (sphereLaw d) = 1 / capacityConst d β := by
  have := isProbabilityMeasure_uniformSphere hd
  rw [energy_eq, integral_sphereLaw]
  simp only [potential_sphereLaw hd (norm_eq_of_mem_sphere _)]
  simp

/-- The second moment `E|M - k_1|² ≤ 2` in Step 2, times the energy. -/
theorem second_moment_sphereLaw (hd : 1 ≤ d) (hβ : 0 < β) {k : Vec d} (hk : ‖k‖ = 1) :
    Integrable (fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k‖ ^ 2)
        ((sphereLaw d).prod (sphereLaw d)) ∧
      ∫ p, gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k‖ ^ 2 ∂((sphereLaw d).prod (sphereLaw d))
        ≤ 2 * energy β (sphereLaw d) := by
  have := isProbabilityMeasure_sphereLaw hd
  set σ := sphereLaw d
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = 1 := by
    rw [ae_iff]
    exact sphereLaw_compl d
  have h1 : ∀ᵐ p ∂(σ.prod σ), ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hσ).and (Measure.quasiMeasurePreserving_snd.ae hσ)
  have hpt : ∀ x y : Vec d, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖mid x y - k‖ ^ 2 ≤ 2 - inner ℝ x k - inner ℝ y k := fun x y hx hy => by
    have h2 : ‖mid x y‖ ≤ 1 := by
      rw [mid, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_add_le x y]
    have h3 : inner ℝ (mid x y) k = (inner ℝ x k + inner ℝ y k) / 2 := by
      rw [mid, real_inner_smul_left, inner_add_left]
      ring
    rw [norm_sub_sq_real, h3, hk]
    nlinarith [norm_nonneg (mid x y)]
  have hin : ∀ x : Vec d, ‖x‖ = 1 → |inner ℝ x k| ≤ 1 := fun x hx => abs_inner_le_one hx hk
  have hK := integrable_gaussKernel_prod (μ := σ) hβ
  have hcK := continuous_gaussKernel (d := d) (β := β)
  have i1 : Integrable (fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * inner ℝ p.1 k) (σ.prod σ) := by
    refine hK.mono' (hcK.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [h1] with p hp
    rw [norm_mul, Real.norm_of_nonneg (gaussKernel_pos _ _).le]
    exact mul_le_of_le_one_right (gaussKernel_pos _ _).le (hin _ hp.1)
  have e1 : ∫ p, gaussKernel β p.1 p.2 * inner ℝ p.1 k ∂(σ.prod σ) = 0 := by
    rw [integral_prod _ i1]
    simp only [integral_mul_const]
    rw [integral_sphereLaw]
    have h4 : ∀ y : Metric.sphere (0 : Vec d) 1, (∫ z, gaussKernel β (y : Vec d) z ∂σ) * inner ℝ (y : Vec d) k
        = 1 / capacityConst d β * inner ℝ k (y : Vec d) := fun y => by
      have := potential_sphereLaw (β := β) hd (norm_eq_of_mem_sphere y)
      rw [potential] at this
      rw [this, real_inner_comm]
    simp only [h4]
    rw [integral_const_mul, integral_uniform_inner_self hd, mul_zero]
  have hsw : ∀ p : Vec d × Vec d, gaussKernel β p.1 p.2 * inner ℝ p.2 k
      = (fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * inner ℝ p.1 k) p.swap := fun p => by
    simp only [Prod.fst_swap, Prod.snd_swap, gaussKernel_comm p.1]
  have i2 : Integrable (fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * inner ℝ p.2 k) (σ.prod σ) := by
    simp only [hsw]
    exact i1.swap
  have e2 : ∫ p, gaussKernel β p.1 p.2 * inner ℝ p.2 k ∂(σ.prod σ) = 0 := by
    simp only [hsw]
    exact (integral_prod_swap (μ := σ) (ν := σ)
      fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * inner ℝ p.1 k).trans e1
  have i3 : Integrable (fun p : Vec d × Vec d => 2 * gaussKernel β p.1 p.2 - gaussKernel β p.1 p.2 * inner ℝ p.1 k
      - gaussKernel β p.1 p.2 * inner ℝ p.2 k) (σ.prod σ) := ((hK.const_mul 2).sub i1).sub i2
  have hle : ∀ᵐ p ∂(σ.prod σ), gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k‖ ^ 2
      ≤ 2 * gaussKernel β p.1 p.2 - gaussKernel β p.1 p.2 * inner ℝ p.1 k - gaussKernel β p.1 p.2 * inner ℝ p.2 k := by
    filter_upwards [h1] with p hp
    refine (mul_le_mul_of_nonneg_left (hpt _ _ hp.1 hp.2) (gaussKernel_pos _ _).le).trans_eq ?_
    ring
  have i4 : Integrable (fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k‖ ^ 2) (σ.prod σ) := by
    refine i3.mono' (hcK.mul (by unfold mid; fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hle] with p hp
    rwa [Real.norm_of_nonneg (mul_nonneg (gaussKernel_pos _ _).le (sq_nonneg _))]
  refine ⟨i4, (integral_mono_ae i4 i3 hle).trans_eq ?_⟩
  have i5 : Integrable (fun p : Vec d × Vec d => 2 * gaussKernel β p.1 p.2 - gaussKernel β p.1 p.2 * inner ℝ p.1 k)
    (σ.prod σ) := (hK.const_mul 2).sub i1
  rw [integral_sub i5 i2, integral_sub (hK.const_mul 2) i1, e1, e2, integral_const_mul, ← energy_eq_prod hβ]
  ring

/-! ## Lifting the query -/

theorem exists_lift {q k : Vec d} (hq : ‖q‖ ≤ 1) (hk : ‖k‖ = 1) : ∃ l : ℝ, 0 ≤ l ∧ ‖mid (q + l • k) k‖ = 1 := by
  have hc : ContinuousOn (fun s : ℝ => ‖q + s • k‖) (Set.Icc 1 3) := by fun_prop
  have h1 : ‖q + (1 : ℝ) • k‖ ≤ 2 := by
    have := norm_add_le q ((1 : ℝ) • k)
    rw [one_smul] at this ⊢
    linarith
  have h2 : 2 ≤ ‖q + (3 : ℝ) • k‖ := by
    have h := norm_sub_le (q + (3 : ℝ) • k) q
    rw [add_sub_cancel_left, norm_smul, hk, Real.norm_of_nonneg (by norm_num)] at h
    linarith
  obtain ⟨s, hs, h3⟩ := intermediate_value_Icc (by norm_num) hc ⟨h1, h2⟩
  dsimp only at h3
  refine ⟨s - 1, by linarith [hs.1], ?_⟩
  have h4 : q + (s - 1) • k + k = q + s • k := by
    rw [sub_smul, one_smul]
    abel
  rw [mid, h4, norm_smul, h3]
  norm_num

/-- Adding a nonnegative multiple of its own unit key to the query does not lower its weight on that key
when all keys are unit vectors. -/
theorem weight_le_lift {ι : Type*} (hβ : 0 < β) (q : Vec d) {k : ι → Vec d} (hk : ∀ i, ‖k i‖ = 1) {J : Finset ι}
    {i : ι} (hi : i ∈ J) {l : ℝ} (hl : 0 ≤ l) :
    Real.exp (β * inner ℝ q (k i)) / ∑ j ∈ J, Real.exp (β * inner ℝ q (k j))
      ≤ gaussKernel β (q + l • k i) (k i) / ∑ j ∈ J, gaussKernel β (q + l • k i) (k j) := by
  rw [ratio_unit _ hk]
  have hS : ∀ p : Vec d, 0 < ∑ j ∈ J, Real.exp (β * inner ℝ p (k j)) := fun p =>
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, hi⟩
  have h1 : Real.exp (β * inner ℝ (q + l • k i) (k i)) = Real.exp (β * inner ℝ q (k i)) * Real.exp (β * l) := by
    rw [← Real.exp_add, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hk]
    ring_nf
  have h2 : ∑ j ∈ J, Real.exp (β * inner ℝ (q + l • k i) (k j)) ≤ (∑ j ∈ J, Real.exp (β * inner ℝ q (k j))) * Real.exp (β * l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Real.exp_add, inner_add_left, real_inner_smul_left]
    refine Real.exp_le_exp.2 ?_
    have h3 := (abs_le.1 (abs_inner_le_one (hk i) (hk j))).2
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hβ.le hl)]
  rw [h1, div_le_div_iff₀ (hS _) (hS _)]
  calc _ ≤ Real.exp (β * inner ℝ q (k i)) * ((∑ j ∈ J, Real.exp (β * inner ℝ q (k j))) * Real.exp (β * l)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by ring

/-! ## The bounds -/

theorem causalTotal_le (hd : 1 ≤ d) (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) {q k : Fin n → Vec d}
    (hq : ∀ i, ‖q i‖ ≤ 1) (hk : ∀ i, ‖k i‖ = 1) :
    causalTotal β q k ≤ capacityConst d β * Real.log n + additiveConst d β := by
  have := isProbabilityMeasure_sphereLaw hd
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  choose l hl hm using fun i => exists_lift (hq i) (hk i)
  obtain ⟨i1, h1⟩ := second_moment_sphereLaw hd hβ (hk 0)
  have h2 := sum_potential_ratio_le hβ (fun i => q i + l i • k i) k
    (fun i => by rw [energy_sphereLaw hd, potential_sphereLaw hd (hm i)]) i1 h1
  have h0 : (Finset.Iic (0 : Fin (n + 1))) = {0} := by
    ext j
    simp
  rw [causalTotal, Fin.sum_univ_succ, h0, Finset.sum_singleton, div_self (Real.exp_pos _).ne']
  have h3 := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) =>
    weight_le_lift hβ (q i.succ) hk (Finset.mem_Iic.2 (le_refl i.succ)) (hl i.succ)
  have h4 := h3.trans h2
  rw [energy_sphereLaw hd, div_div_eq_mul_div, div_one] at h4
  rw [additiveConst]
  push_cast
  linarith

theorem unmaskedTotal_le (hd : 1 ≤ d) (hβ : 0 < β) {n : ℕ} {q k : Fin n → Vec d}
    (hq : ∀ i, ‖q i‖ ≤ 1) (hk : ∀ i, ‖k i‖ = 1) : unmaskedTotal β q k ≤ capacityConst d β := by
  have := isProbabilityMeasure_sphereLaw hd
  choose l hl hm using fun i => exists_lift (hq i) (hk i)
  have h2 := sum_potential_ratio_univ_le (μ := sphereLaw d) hβ (fun i => q i + l i • k i) k
    (fun i => by rw [energy_sphereLaw hd, potential_sphereLaw hd (hm i)])
  rw [energy_sphereLaw hd, one_div_one_div] at h2
  exact (Finset.sum_le_sum fun i _ => weight_le_lift hβ (q i) hk (Finset.mem_univ i) (hl i)).trans h2

theorem distTotal_unit {n : ℕ} (q : Fin n → Vec d) {k : Fin n → Vec d} (hk : ∀ i, ‖k i‖ = 1) :
    distTotal β q k = causalTotal β q k :=
  Finset.sum_congr rfl fun i _ => ratio_unit (q i) hk _ i

/-- Greedy unit keys. One choice of keys serves both heads. -/
theorem exists_unit_keys (hd : 1 ≤ d) (hβ : 0 < β) (n : ℕ) : ∃ k : Fin n → Vec d, (∀ i, ‖k i‖ = 1) ∧
    capacityConst d β * Real.log (1 + n / capacityConst d β) ≤ causalTotal β k k ∧
    (1 ≤ n → (n : ℝ) / (1 + ((n : ℝ) - 1) / capacityConst d β) ≤ unmaskedTotal β k k) := by
  have := isProbabilityMeasure_sphereLaw hd
  have hC := capacityConst_pos hd hβ.le
  obtain ⟨k, hk, h1, h2⟩ := exists_distTotal_ge hβ (sphereLaw_compl d) (one_div_pos.2 hC)
    (fun x hx => potential_sphereLaw hd hx) n
  have hk' : ∀ i, ‖k i‖ = 1 := hk
  refine ⟨k, hk', ?_, fun hn => ?_⟩
  · rw [distTotal_unit k hk', div_div_eq_mul_div, div_one, mul_one_div] at h1
    linarith
  · have h3 := h2 hn
    rw [mul_one_div] at h3
    refine h3.trans_eq (Finset.sum_congr rfl fun i _ => ratio_unit (k i) hk' _ i)

end CausalAttentionLookupCapacityLogLaw
