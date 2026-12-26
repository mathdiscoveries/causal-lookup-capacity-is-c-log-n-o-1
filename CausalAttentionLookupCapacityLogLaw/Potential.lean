/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Bump
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Lemmas 1 and 2 of the written proof

Let `β > 0` and let `μ` be a Borel probability measure on `ℝ^d`. Its potential at `x` is
`U(x) = ∫ e^{-(β/2)|x - y|²} dμ(y)`, and its energy `E` is the integral of `U` against `μ`. The function
`root β μ z = ∫ bump β x z dμ(x)` has `∫ root² = E`. In the notation of the written proof it is `E g`.

* `potential_ratio_le`: the Cauchy–Schwarz step of Lemma 1, for any finite set of keys that contains the own key of the
  query. It is used with the keys `j ≤ i` for the causal mask and with all keys for the head without a mask.
* `sum_potential_ratio_le`: the sum over the positions `2, …, n`, which combines Lemmas 1 and 2. It assumes that `U ≥ E`
  at the midpoint of each query and its key, and that the integral of `e^{-(β/2)|x - y|²} |(x + y)/2 - k_1|²` against
  `μ ⊗ μ` exists and is at most `R E`. The logarithms are compared under the integral, so the separate integrals `V_i`
  of the written proof are not needed.
* `sum_potential_ratio_univ_le`: the sum over all positions when every query sees all keys, again if `U ≥ E` at the
  midpoint of each query and its key.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

open MeasureTheory Filter

variable {d : ℕ} {β : ℝ}

/-- The potential `U(x) = ∫ e^{-(β/2)|x - y|²} dμ(y)`. -/
noncomputable def potential (β : ℝ) (μ : Measure (Vec d)) (x : Vec d) : ℝ := ∫ y, gaussKernel β x y ∂μ

/-- The average `∫ bump β x z dμ(x)` of the bumps. -/
noncomputable def root (β : ℝ) (μ : Measure (Vec d)) (z : Vec d) : ℝ := ∫ x, bump β x z ∂μ

attribute [local irreducible] bump gaussKernel

theorem energy_eq (μ : Measure (Vec d)) : energy β μ = ∫ x, potential β μ x ∂μ := rfl

/-- Exchange of the two integrals for a nonnegative continuous function whose inner integral is known. -/
theorem integral_swap_of_nonneg {P : Type*} [MeasurableSpace P] [TopologicalSpace P] [BorelSpace P]
    [SecondCountableTopology P] {ν : Measure P} [SFinite ν] {F : P → Vec d → ℝ}
    (hF : Continuous (Function.uncurry F)) (hF0 : ∀ x z, 0 ≤ F x z) (hi : ∀ x, Integrable (F x)) {I : P → ℝ}
    (hI : Integrable I ν) (h : ∀ x, ∫ z, F x z = I x) :
    Integrable (fun z => ∫ x, F x z ∂ν) ∧ ∫ z, ∫ x, F x z ∂ν = ∫ x, I x ∂ν := by
  have h1 : Integrable (Function.uncurry F) (ν.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨Eventually.of_forall hi, ?_⟩
    refine hI.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry, Real.norm_of_nonneg (hF0 _ _)]
    exact (h x).symm
  refine ⟨h1.integral_prod_right, ?_⟩
  rw [← integral_integral_swap h1]
  simp_rw [h]

section

variable {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

theorem integrable_gaussKernel (hβ : 0 < β) (x : Vec d) : Integrable (fun y => gaussKernel β x y) μ := by
  refine Integrable.of_bound (C := 1) (continuous_gaussKernel_right x).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (gaussKernel_pos x y).le]
  exact gaussKernel_le_one hβ x y

theorem integrable_gaussKernel_prod (hβ : 0 < β) :
    Integrable (fun p : Vec d × Vec d => gaussKernel β p.1 p.2) (μ.prod μ) := by
  refine Integrable.of_bound (C := 1) continuous_gaussKernel.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (gaussKernel_pos _ _).le]
  exact gaussKernel_le_one hβ _ _

theorem energy_eq_prod (hβ : 0 < β) : energy β μ = ∫ p, gaussKernel β p.1 p.2 ∂(μ.prod μ) :=
  (integral_prod _ (integrable_gaussKernel_prod hβ)).symm

theorem continuous_potential (hβ : 0 < β) : Continuous (potential β μ) := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun x => ?_) (fun x => ?_) (integrable_const _) ?_
  · exact (integrable_gaussKernel hβ x).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (gaussKernel_pos x y).le]
    exact gaussKernel_le_one hβ x y
  · exact Eventually.of_forall fun y => continuous_gaussKernel_left y

theorem potential_mem (hβ : 0 < β) (x : Vec d) : 0 < potential β μ x ∧ potential β μ x ≤ 1 := by
  constructor
  · rw [potential, integral_pos_iff_support_of_nonneg (fun y => (gaussKernel_pos x y).le) (integrable_gaussKernel hβ x)]
    have : Function.support (fun y => gaussKernel β x y) = Set.univ :=
      Set.eq_univ_of_forall fun y => (gaussKernel_pos x y).ne'
    rw [this, measure_univ]
    exact one_pos
  · have h := integral_mono (μ := μ) (integrable_gaussKernel hβ x) (integrable_const 1) fun y => gaussKernel_le_one hβ x y
    simpa [potential] using h

theorem integrable_potential (hβ : 0 < β) : Integrable (potential β μ) μ := by
  refine Integrable.of_bound (C := 1) (continuous_potential hβ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (potential_mem hβ x).1.le]
  exact (potential_mem hβ x).2

theorem energy_mem (hβ : 0 < β) : 0 < energy β μ ∧ energy β μ ≤ 1 := by
  rw [energy_eq]
  constructor
  · rw [integral_pos_iff_support_of_nonneg (fun x => (potential_mem hβ x).1.le) (integrable_potential hβ)]
    have : Function.support (potential β μ) = Set.univ :=
      Set.eq_univ_of_forall fun x => (potential_mem hβ x).1.ne'
    rw [this, measure_univ]
    exact one_pos
  · have h := integral_mono (μ := μ) (integrable_potential hβ) (integrable_const 1) fun x => (potential_mem hβ x).2
    simpa using h

theorem integrable_bump (hβ : 0 < β) (z : Vec d) : Integrable (fun x => bump β x z) μ := by
  refine Integrable.of_bound (C := (2 * β / Real.pi) ^ ((d : ℝ) / 4)) (continuous_bump_left z).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (bump_pos hβ x z).le]
  exact bump_le hβ x z

theorem continuous_root (hβ : 0 < β) : Continuous (root β μ) := by
  refine continuous_of_dominated (bound := fun _ => (2 * β / Real.pi) ^ ((d : ℝ) / 4)) (fun z => ?_) (fun z => ?_)
    (integrable_const _) ?_
  · exact (integrable_bump hβ z).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (bump_pos hβ x z).le]
    exact bump_le hβ x z
  · exact Eventually.of_forall fun x => continuous_bump_right x

theorem root_sq (z : Vec d) : root β μ z ^ 2 = ∫ p, bump β p.1 z * bump β p.2 z ∂(μ.prod μ) := by
  rw [sq, root, ← integral_prod_mul]

theorem integral_root_mul_bump (hβ : 0 < β) (m : Vec d) :
    Integrable (fun z => root β μ z * bump β m z) ∧ ∫ z, root β μ z * bump β m z = potential β μ m := by
  have hc : Continuous (Function.uncurry fun (x z : Vec d) => bump β x z * bump β m z) := by
    unfold bump Function.uncurry
    fun_prop
  have h := integral_swap_of_nonneg (ν := μ) (F := fun x z => bump β x z * bump β m z) (I := fun x => gaussKernel β m x)
    hc
    (fun x z => (mul_pos (bump_pos hβ x z) (bump_pos hβ m z)).le) (fun x => (integral_bump_mul_bump hβ x m).1)
    (integrable_gaussKernel hβ m) (fun x => by rw [(integral_bump_mul_bump hβ x m).2, gaussKernel_comm])
  simp only [integral_mul_const] at h
  exact h

/-- The integral of `w` in Lemma 1, times `E²`. -/
theorem integral_root_sq (hβ : 0 < β) :
    Integrable (fun z => root β μ z ^ 2) ∧ ∫ z, root β μ z ^ 2 = energy β μ := by
  have hc : Continuous (Function.uncurry fun (p : Vec d × Vec d) (z : Vec d) => bump β p.1 z * bump β p.2 z) := by
    unfold bump Function.uncurry
    fun_prop
  simp only [root_sq, energy_eq_prod hβ]
  exact integral_swap_of_nonneg (F := fun (p : Vec d × Vec d) z => bump β p.1 z * bump β p.2 z)
    (I := fun p => gaussKernel β p.1 p.2) hc
    (fun p z => (mul_pos (bump_pos hβ _ z) (bump_pos hβ _ z)).le) (fun p => (integral_bump_mul_bump hβ _ _).1)
    (integrable_gaussKernel_prod hβ) (fun p => (integral_bump_mul_bump hβ _ _).2)

/-- The second moment of `w` about a point, times `E²`. Lemma 2 computes it through a mixture of Gaussian laws. -/
theorem integral_root_sq_mul_dist (hβ : 0 < β) (k : Vec d)
    (hi : Integrable (fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k‖ ^ 2) (μ.prod μ)) :
    Integrable (fun z => root β μ z ^ 2 * ‖z - k‖ ^ 2) ∧
      ∫ z, root β μ z ^ 2 * ‖z - k‖ ^ 2
        = ∫ p, gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k‖ ^ 2 ∂(μ.prod μ) + energy β μ * (d / (4 * β)) := by
  have hc : Continuous (Function.uncurry fun (p : Vec d × Vec d) (z : Vec d) =>
      bump β p.1 z * bump β p.2 z * ‖z - k‖ ^ 2) := by
    unfold bump Function.uncurry
    fun_prop
  have hi2 := (integrable_gaussKernel_prod (μ := μ) hβ).mul_const (d / (4 * β) : ℝ)
  have h := integral_swap_of_nonneg (ν := μ.prod μ)
    (F := fun (p : Vec d × Vec d) z => bump β p.1 z * bump β p.2 z * ‖z - k‖ ^ 2)
    (I := fun p => gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k‖ ^ 2 + gaussKernel β p.1 p.2 * (d / (4 * β)))
    hc
    (fun p z => mul_nonneg (mul_pos (bump_pos hβ _ z) (bump_pos hβ _ z)).le (sq_nonneg _))
    (fun p => (integral_bump_mul_bump_mul_dist hβ _ _ k).1)
    (hi.add hi2) (fun p => by rw [(integral_bump_mul_bump_mul_dist hβ _ _ k).2, mul_add])
  rw [integral_add hi hi2, integral_mul_const, ← energy_eq_prod hβ] at h
  simp only [integral_mul_const, ← root_sq] at h
  exact h

/-! ## The Cauchy–Schwarz step -/

variable {ι : Type*}

theorem ratio_mem (hβ : 0 < β) (k : ι → Vec d) {J : Finset ι} {i : ι} (hi : i ∈ J) (z : Vec d) :
    0 ≤ bump β (k i) z / ∑ j ∈ J, bump β (k j) z ∧ bump β (k i) z / ∑ j ∈ J, bump β (k j) z ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => bump β (k j) z) (fun j _ => (bump_pos hβ (k j) z).le) hi
  have h1 := bump_pos hβ (k i) z
  exact ⟨div_nonneg h1.le (h1.le.trans h), div_le_one_of_le₀ h (h1.le.trans h)⟩

theorem integrable_root_sq_ratio (hβ : 0 < β) (k : ι → Vec d) {J : Finset ι} {i : ι} (hi : i ∈ J) :
    Integrable fun z => root β μ z ^ 2 * (bump β (k i) z / ∑ j ∈ J, bump β (k j) z) := by
  have hc : ∀ j, Continuous fun z => bump β (k j) z := fun j => continuous_bump_right (k j)
  refine (integral_root_sq (μ := μ) hβ).1.mono' (Continuous.aestronglyMeasurable
    (((continuous_root hβ).pow 2).mul ((hc i).div (continuous_finsetSum _ fun j _ => hc j) fun z =>
      (Finset.sum_pos (fun j _ => bump_pos hβ (k j) z) ⟨i, hi⟩).ne'))) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ratio_mem hβ k hi z).1)]
  exact mul_le_of_le_one_right (sq_nonneg _) (ratio_mem hβ k hi z).2

/-- The Cauchy–Schwarz step in the proof of Lemma 1, obtained from the square of a difference under the integral. -/
theorem potential_ratio_le (hβ : 0 < β) (k : ι → Vec d) {J : Finset ι} {i : ι} (hi : i ∈ J) (p : Vec d) :
    potential β μ (mid p (k i)) ^ 2 * (gaussKernel β p (k i) / ∑ j ∈ J, gaussKernel β p (k j))
      ≤ ∫ z, root β μ z ^ 2 * (bump β (k i) z / ∑ j ∈ J, bump β (k j) z) := by
  set U := potential β μ (mid p (k i))
  set K := gaussKernel β p (k i)
  set W := ∑ j ∈ J, gaussKernel β p (k j) with hW
  have hK : 0 < K := gaussKernel_pos _ _
  have hWpos : 0 < W := Finset.sum_pos (fun j _ => gaussKernel_pos _ _) ⟨i, hi⟩
  obtain ⟨i1, e1⟩ := integral_root_mul_bump (μ := μ) hβ (mid p (k i))
  have i2 : Integrable fun z => ∑ j ∈ J, bump β p z * bump β (k j) z :=
    integrable_finsetSum _ fun j _ => (integral_bump_mul_bump hβ p (k j)).1
  have e2 : ∫ z, ∑ j ∈ J, bump β p z * bump β (k j) z = W := by
    rw [integral_finsetSum _ fun j _ => (integral_bump_mul_bump hβ p (k j)).1]
    exact Finset.sum_congr rfl fun j _ => (integral_bump_mul_bump hβ p (k j)).2
  set c := U / W with hc
  have h : ∫ z, (2 * c * K * (root β μ z * bump β (mid p (k i)) z)
      - c ^ 2 * K * ∑ j ∈ J, bump β p z * bump β (k j) z)
      ≤ ∫ z, root β μ z ^ 2 * (bump β (k i) z / ∑ j ∈ J, bump β (k j) z) := by
    refine integral_mono ((i1.const_mul _).sub (i2.const_mul _)) (integrable_root_sq_ratio hβ k hi) fun z => ?_
    dsimp only
    have hG : 0 < ∑ j ∈ J, bump β (k j) z := Finset.sum_pos (fun j _ => bump_pos hβ (k j) z) ⟨i, hi⟩
    have hA := bump_pos hβ (k i) z
    have hAB : bump β p z * bump β (k i) z = K * bump β (mid p (k i)) z ^ 2 := bump_mul_bump p (k i) z
    rw [← Finset.mul_sum]
    generalize ∑ j ∈ J, bump β (k j) z = G at hG
    generalize bump β (k i) z = A at hA hAB
    generalize bump β p z = B at hAB
    generalize bump β (mid p (k i)) z = m at hAB
    generalize root β μ z = g
    have h0 : 0 ≤ (g * A - c * K * m * G) ^ 2 / (A * G) := by positivity
    have h1 : (g * A - c * K * m * G) ^ 2 / (A * G)
        = g ^ 2 * (A / G) - 2 * c * K * (g * m) + c ^ 2 * K * (K * m ^ 2) * G / A := by
      field_simp
      ring
    rw [h1, ← hAB] at h0
    have h2 : c ^ 2 * K * (B * A) * G / A = c ^ 2 * K * (B * G) := by field_simp
    rw [h2] at h0
    linarith
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e1, e2] at h
  refine le_trans (le_of_eq ?_) h
  rw [hc]
  field_simp
  ring

/-! ## Sums over the positions -/

/-- `1 - 1/x ≤ log x`, summed over the positions: the increments of `log G_i` in Lemma 1. -/
theorem sum_ratio_le_log (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ i : Fin n, w i.succ / ∑ j ∈ Finset.Iic i.succ, w j ≤ Real.log (∑ j, w j) - Real.log (w 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i => w i.castSucc) fun i => hw _
    rw [Fin.sum_univ_castSucc]
    have h2 : ∀ i : Fin n, ∑ j ∈ Finset.Iic i.castSucc.succ, w j = ∑ j ∈ Finset.Iic i.succ, w j.castSucc := fun i => by
      rw [Fin.succ_castSucc, ← Fin.map_castSuccEmb_Iic, Finset.sum_map]
      rfl
    have h3 : (Finset.Iic (Fin.last n).succ : Finset (Fin (n + 2))) = Finset.univ := by
      ext j
      simp [Fin.le_last]
    simp only [h2, h3]
    have hS : 0 < ∑ j : Fin (n + 1), w j.castSucc := Finset.sum_pos (fun j _ => hw _) Finset.univ_nonempty
    have hl := hw (Fin.last (n + 1))
    have h4 := Real.log_le_sub_one_of_pos (div_pos hS (add_pos hS hl))
    rw [Real.log_div hS.ne' (add_pos hS hl).ne'] at h4
    have h5 : (∑ j : Fin (n + 1), w j.castSucc) / (∑ j : Fin (n + 1), w j.castSucc + w (Fin.last (n + 1))) - 1
        = -(w (Fin.last (n + 1)) / (∑ j : Fin (n + 1), w j.castSucc + w (Fin.last (n + 1)))) := by
      field_simp
      ring
    rw [h5] at h4
    simp only [Fin.castSucc_zero] at h1
    simp only [Fin.succ_castSucc, Fin.succ_last, Nat.succ_eq_add_one]
    rw [Fin.sum_univ_castSucc (n := n + 1)]
    linarith

/-- Lemmas 1 and 2 together, summed over the positions after the first. -/
theorem sum_potential_ratio_le (hβ : 0 < β) {n : ℕ} (p k : Fin (n + 1) → Vec d) {R : ℝ}
    (hU : ∀ i, energy β μ ≤ potential β μ (mid (p i) (k i)))
    (hi : Integrable (fun p : Vec d × Vec d => gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k 0‖ ^ 2) (μ.prod μ))
    (hR : ∫ p, gaussKernel β p.1 p.2 * ‖mid p.1 p.2 - k 0‖ ^ 2 ∂(μ.prod μ) ≤ R * energy β μ) :
    ∑ i : Fin n, gaussKernel β (p i.succ) (k i.succ) / ∑ j ∈ Finset.Iic i.succ, gaussKernel β (p i.succ) (k j)
      ≤ (Real.log (n + 1) + β * R + d / 4) / energy β μ := by
  obtain ⟨hE, -⟩ := energy_mem (μ := μ) hβ
  set E := energy β μ
  obtain ⟨i1, e1⟩ := integral_root_sq (μ := μ) hβ
  obtain ⟨i2, e2⟩ := integral_root_sq_mul_dist hβ (k 0) hi
  have i3 : ∀ i : Fin n, Integrable fun z =>
      root β μ z ^ 2 * (bump β (k i.succ) z / ∑ j ∈ Finset.Iic i.succ, bump β (k j) z) := fun i =>
    integrable_root_sq_ratio hβ k (Finset.mem_Iic.2 le_rfl)
  have h1 : ∀ i : Fin n, E ^ 2 * (gaussKernel β (p i.succ) (k i.succ) /
      ∑ j ∈ Finset.Iic i.succ, gaussKernel β (p i.succ) (k j))
      ≤ ∫ z, root β μ z ^ 2 * (bump β (k i.succ) z / ∑ j ∈ Finset.Iic i.succ, bump β (k j) z) := fun i => by
    refine le_trans ?_ (potential_ratio_le hβ k (Finset.mem_Iic.2 le_rfl) (p i.succ))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE.le (hU _) 2) ?_
    exact div_nonneg (gaussKernel_pos _ _).le (Finset.sum_nonneg fun j _ => (gaussKernel_pos _ _).le)
  have h2 : ∑ i : Fin n, ∫ z, root β μ z ^ 2 * (bump β (k i.succ) z / ∑ j ∈ Finset.Iic i.succ, bump β (k j) z)
      ≤ ∫ z, (Real.log (n + 1) * root β μ z ^ 2 + β * (root β μ z ^ 2 * ‖z - k 0‖ ^ 2)) := by
    rw [← integral_finsetSum _ fun i _ => i3 i]
    refine integral_mono (integrable_finsetSum _ fun i _ => i3 i) ((i1.const_mul _).add (i2.const_mul _)) fun z => ?_
    dsimp only
    rw [← Finset.mul_sum]
    have h3 := sum_ratio_le_log n (fun j => bump β (k j) z) fun j => bump_pos hβ _ _
    have hc : 0 < (2 * β / Real.pi) ^ ((d : ℝ) / 4) := by
      have := Real.pi_pos
      positivity
    have h4 : ∑ j, bump β (k j) z ≤ (n + 1) * (2 * β / Real.pi) ^ ((d : ℝ) / 4) := by
      refine (Finset.sum_le_sum fun j _ => bump_le hβ (k j) z).trans_eq ?_
      simp
    have h5 := Real.log_le_log (Finset.sum_pos (fun j _ => bump_pos hβ (k j) z) Finset.univ_nonempty) h4
    rw [Real.log_mul (by positivity) hc.ne'] at h5
    have h6 : Real.log (bump β (k 0) z) = Real.log ((2 * β / Real.pi) ^ ((d : ℝ) / 4)) + -β * ‖z - k 0‖ ^ 2 := by
      rw [bump, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [h6] at h3
    have h7 := mul_le_mul_of_nonneg_left (h3.trans (sub_le_sub_right h5 _)) (sq_nonneg (root β μ z))
    refine h7.trans_eq ?_
    ring
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e1, e2] at h2
  have h8 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i).trans h2
  rw [← Finset.mul_sum] at h8
  have h9 : β * (E * (d / (4 * β))) = E * (d / 4) := by field_simp
  have h10 := mul_le_mul_of_nonneg_left hR hβ.le
  rw [le_div_iff₀ hE]
  refine le_of_mul_le_mul_left ?_ hE
  rw [mul_add, h9] at h8
  calc _ = E ^ 2 * _ := by rw [sq, mul_comm _ E, ← mul_assoc]
    _ ≤ _ := h8
    _ ≤ E * (Real.log (n + 1) + β * R + d / 4) := by linarith

/-- The upper bound for the head without a mask, in Step 6 of the written proof. -/
theorem sum_potential_ratio_univ_le (hβ : 0 < β) {n : ℕ} (p k : Fin n → Vec d)
    (hU : ∀ i, energy β μ ≤ potential β μ (mid (p i) (k i))) :
    ∑ i, gaussKernel β (p i) (k i) / ∑ j, gaussKernel β (p i) (k j) ≤ 1 / energy β μ := by
  obtain ⟨hE, -⟩ := energy_mem (μ := μ) hβ
  set E := energy β μ
  obtain ⟨i1, e1⟩ := integral_root_sq (μ := μ) hβ
  have h1 : ∀ i, E ^ 2 * (gaussKernel β (p i) (k i) / ∑ j, gaussKernel β (p i) (k j))
      ≤ ∫ z, root β μ z ^ 2 * (bump β (k i) z / ∑ j, bump β (k j) z) := fun i => by
    refine le_trans ?_ (potential_ratio_le hβ k (Finset.mem_univ i) (p i))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE.le (hU _) 2) ?_
    exact div_nonneg (gaussKernel_pos _ _).le (Finset.sum_nonneg fun j _ => (gaussKernel_pos _ _).le)
  have h2 : ∑ i, ∫ z, root β μ z ^ 2 * (bump β (k i) z / ∑ j, bump β (k j) z) ≤ E := by
    rw [← integral_finsetSum _ fun i _ => integrable_root_sq_ratio hβ k (Finset.mem_univ i), show E = _ from e1.symm]
    refine integral_mono (integrable_finsetSum _ fun i _ => integrable_root_sq_ratio hβ k (Finset.mem_univ i)) i1 fun z => ?_
    dsimp only
    rw [← Finset.mul_sum, ← Finset.sum_div]
    exact mul_le_of_le_one_right (sq_nonneg _) (div_self_le_one _)
  have h3 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i).trans h2
  rw [← Finset.mul_sum] at h3
  rw [le_div_iff₀ hE]
  refine le_of_mul_le_mul_left ?_ hE
  calc _ = E ^ 2 * _ := by rw [sq, mul_comm _ E, ← mul_assoc]
    _ ≤ _ := h3
    _ = E * 1 := (mul_one E).symm

end

end CausalAttentionLookupCapacityLogLaw
