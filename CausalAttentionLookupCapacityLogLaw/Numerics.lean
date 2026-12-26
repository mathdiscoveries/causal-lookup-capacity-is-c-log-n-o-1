/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Integer bounds for the example of Remark 5

Taylor polynomials with remainders, written with integers, for `cos x` with `0 ≤ x ≤ 5` and for `e^x` with
`0 ≤ x ≤ 64`. The table `expTable` lists integers `t_m`, `m < 150`, such that `e^{20 (cos(1 + 4m/149) + 1)}` lies
between `t_m` and `t_m + 2`. The kernel evaluates the integer inequalities.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

/-! ## The cosine -/

theorem re_expSum (x : ℝ) (k : ℕ) :
    (∑ m ∈ Finset.range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re
      = ∑ j ∈ Finset.range k, (-1) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re,
      Complex.add_re, ih, Finset.sum_range_succ]
    have h1 : ((x : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)
        = (((-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
      push_cast
      ring
    have h2 : ((x : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)
        = (((-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
      push_cast
      ring
    rw [h1, h2, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem abs_cos_sub_le {x : ℝ} (h0 : 0 ≤ x) (h5 : x ≤ 5) :
    |Real.cos x - ∑ j ∈ Finset.range 20, (-1) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤ 1 / 10 ^ 16 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = x := by simp [abs_of_nonneg h0]
  have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * 20) (by
    rw [hn, div_le_iff₀ (by positivity)]
    norm_num
    linarith)
  rw [hn] at h
  have h1 := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, re_expSum, Complex.exp_ofReal_mul_I_re] at h1
  refine h1.trans ?_
  have h2 : x ^ (2 * 20) ≤ 5 ^ (2 * 20) := pow_le_pow_left₀ h0 h5 _
  have h3 : x ^ (2 * 20) / ((2 * 20).factorial : ℝ) ≤ 5 ^ (2 * 20) / ((2 * 20).factorial : ℝ) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  refine (mul_le_mul_of_nonneg_right h3 (by norm_num)).trans ?_
  norm_num [Nat.factorial]

/-- The numerator of the Taylor polynomial of the cosine at `a/149`, of degree `38`. -/
def cosNum (a : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 20, (-1) ^ j * (a ^ (2 * j) * 149 ^ (38 - 2 * j) * (Nat.factorial 38 / Nat.factorial (2 * j)) : ℕ)

/-- The denominator that belongs to `cosNum`. -/
def cosDen : ℕ := 149 ^ 38 * Nat.factorial 38

theorem cosDen_pos : (0 : ℝ) < cosDen := by
  unfold cosDen
  positivity

theorem cosNum_div (a : ℕ) : (cosNum a : ℝ) / cosDen
    = ∑ j ∈ Finset.range 20, (-1) ^ j * ((a : ℝ) / 149) ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  rw [cosNum, cosDen, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : 2 * j ≤ 38 := by
    have := Finset.mem_range.1 hj
    omega
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (by positivity)]
  have h : (149 : ℝ) ^ 38 = 149 ^ (38 - 2 * j) * 149 ^ (2 * j) := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  rw [h, div_pow]
  field_simp
  norm_num

theorem abs_cos_sub_cosNum_le {a : ℕ} (h : a ≤ 745) : |Real.cos ((a : ℝ) / 149) - cosNum a / cosDen| ≤ 1 / 10 ^ 16 := by
  rw [cosNum_div]
  refine abs_cos_sub_le (by positivity) ?_
  rw [div_le_iff₀ (by norm_num)]
  have : (a : ℝ) ≤ 745 := by exact_mod_cast h
  linarith

/-! ## The exponential function -/

/-- The numerator of the Taylor polynomial of degree `15` of `e^y` at `y = u / (32 · 10^15)`. -/
def expNum (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 16, u ^ j * (32 * 10 ^ 15) ^ (16 - j) * (Nat.factorial 16 / Nat.factorial j)

/-- The denominator that belongs to `expNum`. -/
def expDen : ℕ := (32 * 10 ^ 15) ^ 16 * Nat.factorial 16

theorem expDen_pos : (0 : ℝ) < expDen := by
  unfold expDen
  positivity

theorem expNum_div (u : ℕ) : (expNum u : ℝ) / expDen
    = ∑ j ∈ Finset.range 16, ((u : ℝ) / (32 * 10 ^ 15)) ^ j / (j.factorial : ℝ) := by
  rw [expNum, expDen, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 16 := (Finset.mem_range.1 hj).le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (by positivity)]
  have h : ((32 : ℝ) * 10 ^ 15) ^ 16 = (32 * 10 ^ 15) ^ (16 - j) * (32 * 10 ^ 15) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  rw [h, div_pow]
  field_simp

theorem exp_split (u : ℕ) : Real.exp (20 * ((u : ℝ) / 10 ^ 16)) = Real.exp ((u : ℝ) / (32 * 10 ^ 15)) ^ 64 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem le_exp_of_check {t u : ℕ} (h : t * expDen ^ 64 ≤ expNum u ^ 64) :
    (t : ℝ) ≤ Real.exp (20 * ((u : ℝ) / 10 ^ 16)) := by
  have h1 : (expNum u : ℝ) / expDen ≤ Real.exp ((u : ℝ) / (32 * 10 ^ 15)) := by
    rw [expNum_div]
    exact Real.sum_le_exp_of_nonneg (by positivity) _
  rw [exp_split]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h1 64)
  rw [div_pow, le_div_iff₀ (pow_pos expDen_pos _)]
  exact_mod_cast h

theorem exp_le_of_check {t u : ℕ} (hu : u ≤ 32 * 10 ^ 15) (h : (expNum u + 2 * u ^ 16 * 1) ^ 64 ≤ t * expDen ^ 64) :
    Real.exp (20 * ((u : ℝ) / 10 ^ 16)) ≤ t := by
  have hy : (u : ℝ) / (32 * 10 ^ 15) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hu
  have h1 : Real.exp ((u : ℝ) / (32 * 10 ^ 15)) ≤ ((expNum u + 2 * u ^ 16 * 1 : ℕ) : ℝ) / expDen := by
    refine (Real.exp_bound' (by positivity) hy (n := 16) (by norm_num)).trans ?_
    push_cast
    rw [add_div, expNum_div]
    refine add_le_add_right ?_ _
    rw [expDen, div_pow]
    push_cast
    rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (0 : ℝ) ≤ (u : ℝ) ^ 16 * ((32 * 10 ^ 15) ^ 16 * (Nat.factorial 16 : ℝ)) := by positivity
    linarith
  rw [exp_split]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le h1 64).trans ?_
  rw [div_pow, div_le_iff₀ (pow_pos expDen_pos _)]
  exact_mod_cast h

/-! ## The table -/

/-- For `m < 150`, an integer just below `10^16 (cos((149 + 4m)/149) + 1)`. -/
def cosPoint (m : ℕ) : ℕ := (((cosNum (149 + 4 * m) + cosDen) * 10 ^ 16 / cosDen : ℤ) - 1).toNat

/-- The integers `t_m`, for `m < 150`. -/
def expTable : List ℕ := [
  23927418080666, 15171051472064, 9547642205665, 5965984699176, 3702719782325, 2283292546005, 1399444175091,
  852817531440, 516913877323, 311744277663, 187135112983, 111853170235, 66594536659, 39508313525, 23364762664,
  13779125233, 8106522347, 4759553491, 2789865030, 1633250143, 955305590, 558495762, 326477601, 190902175,
  111701828, 65428857, 38380041, 22554620, 13283912, 7844089, 4645687, 2760655, 1646616, 986170, 593268,
  358632, 217923, 133159, 81847, 50624, 31519, 19761, 12480, 7942, 5094, 3294, 2149, 1414, 939, 630, 426, 291,
  201, 140, 99, 71, 51, 37, 27, 20, 15, 12, 9, 7, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4, 5, 6, 8, 10, 13, 17, 23, 31, 43, 59, 82, 116, 165, 237, 345, 508, 753, 1128,
  1706, 2603, 4006, 6218, 9729, 15343, 24375, 39002, 62832, 101877, 166196, 272685, 449826, 745784, 1242251,
  2078131, 3490142, 5882443, 9946111, 16864191, 28663491, 48817776, 83280938, 142254091, 243202424, 415994102,
  711630553, 1217032313, 2079992637, 3551124629, 6054064598, 10302396177, 17493355082, 29626881763,
  50027851476, 84195110032, 141171840081]

/-- The entry `t_m`. -/
def expEntry (m : ℕ) : ℕ := expTable.getD m 0

/-- The integer inequalities for the entry `t_m`. -/
def EntryOk (m : ℕ) : Prop :=
  (cosPoint m : ℤ) * cosDen ≤ (cosNum (149 + 4 * m) + cosDen) * 10 ^ 16 - cosDen ∧
  (cosNum (149 + 4 * m) + cosDen) * 10 ^ 16 + cosDen ≤ ((cosPoint m + 3 : ℕ) : ℤ) * cosDen ∧
  cosPoint m + 3 ≤ 32 * 10 ^ 15 ∧
  expEntry m * expDen ^ 64 ≤ expNum (cosPoint m) ^ 64 ∧
  (expNum (cosPoint m + 3) + 2 * (cosPoint m + 3) ^ 16 * 1) ^ 64 ≤ (expEntry m + 2) * expDen ^ 64

instance (m : ℕ) : Decidable (EntryOk m) := by
  unfold EntryOk
  infer_instance

theorem entryOk : ∀ m < 150, EntryOk m := by
  decide +kernel

theorem exp_cos_mem {m : ℕ} (hm : m < 150) :
    (expEntry m : ℝ) ≤ Real.exp (20 * (Real.cos (1 + 4 * (m : ℝ) / 149) + 1)) ∧
      Real.exp (20 * (Real.cos (1 + 4 * (m : ℝ) / 149) + 1)) ≤ expEntry m + 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := entryOk m hm
  have hx : (1 : ℝ) + 4 * (m : ℝ) / 149 = ((149 + 4 * m : ℕ) : ℝ) / 149 := by
    push_cast
    ring
  have hc := abs_le.1 (abs_cos_sub_cosNum_le (a := 149 + 4 * m) (by omega))
  rw [← hx] at hc
  have hD := cosDen_pos
  have h1' : (cosPoint m : ℝ) * cosDen ≤ (cosNum (149 + 4 * m) + cosDen) * 10 ^ 16 - cosDen := by exact_mod_cast h1
  have h2' : ((cosNum (149 + 4 * m) : ℝ) + cosDen) * 10 ^ 16 + cosDen ≤ ((cosPoint m + 3 : ℕ) : ℝ) * cosDen := by
    exact_mod_cast h2
  set r : ℝ := (cosNum (149 + 4 * m) : ℝ) / cosDen with hr
  have hr' : (cosNum (149 + 4 * m) : ℝ) = r * cosDen := by rw [hr, div_mul_cancel₀ _ hD.ne']
  rw [hr'] at h1' h2'
  have h6 : (cosPoint m : ℝ) ≤ (r + 1) * 10 ^ 16 - 1 := le_of_mul_le_mul_right (by linarith) hD
  have h7 : (r + 1) * 10 ^ 16 + 1 ≤ ((cosPoint m + 3 : ℕ) : ℝ) := le_of_mul_le_mul_right (by linarith) hD
  constructor
  · refine (le_exp_of_check h4).trans (Real.exp_le_exp.2 ?_)
    have : (cosPoint m : ℝ) / 10 ^ 16 ≤ r + 1 - 1 / 10 ^ 16 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith [hc.1]
  · have h8 := exp_le_of_check h3 h5
    push_cast at h8
    refine le_trans (Real.exp_le_exp.2 ?_) h8
    have : r + 1 + 1 / 10 ^ 16 ≤ ((cosPoint m : ℝ) + 3) / 10 ^ 16 := by
      rw [le_div_iff₀ (by positivity)]
      push_cast at h7
      linarith
    linarith [hc.2]

end CausalAttentionLookupCapacityLogLaw
