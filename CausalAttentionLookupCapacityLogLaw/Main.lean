/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Attained
public import CausalAttentionLookupCapacityLogLaw.Bias
public import CausalAttentionLookupCapacityLogLaw.ConvexSet
public import CausalAttentionLookupCapacityLogLaw.Example
public import CausalAttentionLookupCapacityLogLaw.Limits
public import CausalAttentionLookupCapacityLogLaw.Sphere

/-!
# The main theorems

This module proves the main result, the statements about the constant and about the head without a mask, Theorem 1, the
consequence of Theorem 2, and Corollary 3. The other compared theorems are `convex_bounds` in `ConvexSet`, `key_biases`
in `Bias`, and `additive_term_one_fails` in `Example`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace CausalAttentionLookupCapacityLogLaw

/-- For `d ≥ 2` and `β > 0`, the average of `e^{β⟨x, y⟩}` over a uniform unit vector `y` is `Φ_d(β)` for every
unit vector `x`. -/
theorem sphere_mean_constant (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) (x : Vec d) (hx : ‖x‖ = 1) :
    sphereMean β x = Phi d β :=
  sphereMean_eq_Phi (by omega) β hx

/-- The head without a mask, for `d ≥ 2`, `β > 0` and `n ≥ 1`. The largest total for unit queries and keys
exists and is at most `C`. Some unit keys with `q_i = k_i` have a total of at least `n / (1 + (n - 1)/C)`. -/
theorem unmasked_capacity (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest (unmaskedValues d β n) (unmaskedMax d β n) ∧
    unmaskedMax d β n ≤ capacityConst d β ∧
    ∃ k : Fin n → Vec d, (∀ i, ‖k i‖ = 1) ∧
      (n : ℝ) / (1 + ((n : ℝ) - 1) / capacityConst d β) ≤ unmaskedTotal β k k := by
  have hd1 : 1 ≤ d := by omega
  have h1 := isGreatest_unmaskedMax (β := β) (n := n) hd1
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨q, k, hq, hk, h2⟩ := h1.1
    rw [h2]
    exact unmaskedTotal_le hd1 hβ (fun i => (hq i).le) hk
  · obtain ⟨k, hk, -, h2⟩ := exists_unit_keys hd1 hβ n
    exact ⟨k, hk, h2 hn⟩

/-- Theorem 1, the bounds. For `d ≥ 2`, `β > 0` and `n ≥ 1` the maxima `S_n^=` and `S_n` exist and
`C log(1 + n/C) ≤ S_n^= ≤ S_n ≤ C log n + B(d, β)`. The upper bound `C log n + B(d, β)` also holds for the total
of every choice of queries with `|q_i| ≤ 1` and unit keys. -/
theorem sphere_bounds (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest (tiedValues d β n) (tiedMax d β n) ∧
    IsGreatest (causalValues d β n) (causalMax d β n) ∧
    capacityConst d β * Real.log (1 + n / capacityConst d β) ≤ tiedMax d β n ∧
    tiedMax d β n ≤ causalMax d β n ∧
    causalMax d β n ≤ capacityConst d β * Real.log n + additiveConst d β ∧
    ∀ q k : Fin n → Vec d, (∀ i, ‖q i‖ ≤ 1) → (∀ i, ‖k i‖ = 1) →
      causalTotal β q k ≤ capacityConst d β * Real.log n + additiveConst d β := by
  have hd1 : 1 ≤ d := by omega
  have h1 := isGreatest_tiedMax (β := β) (n := n) hd1
  have h2 := isGreatest_causalMax (β := β) (n := n) hd1
  refine ⟨h1, h2, ?_, ?_, ?_, fun q k hq hk => causalTotal_le hd1 hβ hn hq hk⟩
  · obtain ⟨k, hk, h3, -⟩ := exists_unit_keys hd1 hβ n
    exact h3.trans (h1.2 ⟨k, hk, rfl⟩)
  · obtain ⟨k, hk, h3⟩ := h1.1
    exact h2.2 ⟨k, k, hk, hk, h3⟩
  · obtain ⟨q, k, hq, hk, h3⟩ := h2.1
    rw [h3]
    exact causalTotal_le hd1 hβ hn (fun i => (hq i).le) hk

/-- Theorem 1, the consequences. For fixed `d ≥ 2` and `β > 0`, both `S_n / log n` and `S_n^= / log n` tend to
`C` as `n → ∞`, and one number `B` bounds both `|S_n - C log n|` and `|S_n^= - C log n|` for all `n ≥ 1`. -/
theorem sphere_asymptotics (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => causalMax d β n / Real.log n) atTop (𝓝 (capacityConst d β)) ∧
    Tendsto (fun n : ℕ => tiedMax d β n / Real.log n) atTop (𝓝 (capacityConst d β)) ∧
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n →
      |causalMax d β n - capacityConst d β * Real.log n| ≤ B ∧
      |tiedMax d β n - capacityConst d β * Real.log n| ≤ B := by
  have hC := capacityConst_pos (d := d) (by omega) hβ.le
  have h : ∀ n : ℕ, 1 ≤ n →
      |causalMax d β n - capacityConst d β * Real.log n|
        ≤ |additiveConst d β| + |capacityConst d β * Real.log (capacityConst d β)| ∧
      |tiedMax d β n - capacityConst d β * Real.log n|
        ≤ |additiveConst d β| + |capacityConst d β * Real.log (capacityConst d β)| := fun n hn => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := sphere_bounds d hd β hβ n hn
    have h4 := log_lower hC hn
    exact ⟨abs_sub_le_of_bounds (h4.trans (h1.trans h2)) h3, abs_sub_le_of_bounds (h4.trans h1) (h2.trans h3)⟩
  exact ⟨tendsto_div_log fun n hn => (h n hn).1, tendsto_div_log fun n hn => (h n hn).2, _, h⟩

/-- Theorem 2, the consequence. For a fixed nonempty compact convex set `X` and fixed `β > 0`, one number `B`
bounds both `|S_n(X) - log(n)/E(X)|` and `|S_n^=(X) - log(n)/E(X)|` for all `n ≥ 1`. -/
theorem convex_asymptotics (d : ℕ) (β : ℝ) (hβ : 0 < β) (X : Set (Vec d)) (hne : X.Nonempty)
    (hcomp : IsCompact X) (hconv : Convex ℝ X) :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n →
      |distMax β X n - Real.log n / minEnergy β X| ≤ B ∧
      |tiedDistMax β X n - Real.log n / minEnergy β X| ≤ B := by
  have hE := minEnergy_pos hβ hcomp hne
  set E := minEnergy β X with hEdef
  refine ⟨|(β * Metric.diam X ^ 2 + (d : ℝ) / 4) / E + 1| + |1 / E * Real.log (1 / E)|, fun n hn => ?_⟩
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := convex_bounds d β hβ X hne hcomp hconv n hn
  have h4 := log_lower (one_div_pos.2 hE) hn
  rw [div_div_eq_mul_div, div_one, one_div_mul_eq_div, one_div_mul_eq_div E (Real.log (1 + _))] at h4
  have h5 : (Real.log n + β * Metric.diam X ^ 2 + (d : ℝ) / 4) / E + 1
      = Real.log n / E + ((β * Metric.diam X ^ 2 + (d : ℝ) / 4) / E + 1) := by ring
  rw [← hEdef] at h1 h3
  rw [h5] at h3
  exact ⟨abs_sub_le_of_bounds (h4.trans (h1.trans h2)) h3, abs_sub_le_of_bounds (h4.trans h1) (h2.trans h3)⟩

/-- Corollary 3. Let `d ≥ 2`, `β > 0`, `n ≥ 1` and `0 ≤ ε < 1`. If unit queries and unit keys have a total of at
least `(1 - ε) n`, then `(1 - ε) n ≤ C log n + B(d, β)`, and `n ≤ 2a (log(2a) - 1) + 2b` with `a = C/(1 - ε)` and
`b = B(d, β)/(1 - ε)`. -/
theorem context_length_limit (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 1 ≤ n)
    (q k : Fin n → Vec d) (hq : ∀ i, ‖q i‖ = 1) (hk : ∀ i, ‖k i‖ = 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hT : (1 - ε) * n ≤ causalTotal β q k) :
    (1 - ε) * n ≤ capacityConst d β * Real.log n + additiveConst d β ∧
    (n : ℝ) ≤ 2 * (capacityConst d β / (1 - ε)) *
        (Real.log (2 * (capacityConst d β / (1 - ε))) - 1) +
      2 * (additiveConst d β / (1 - ε)) := by
  have hd1 : 1 ≤ d := by omega
  have h1 := hT.trans (causalTotal_le hd1 hβ hn (fun i => (hq i).le) hk)
  have h2 : 0 < 1 - ε := by linarith
  refine ⟨h1, le_of_le_log (div_pos (capacityConst_pos hd1 hβ.le) h2) (by exact_mod_cast hn) ?_⟩
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h2]
  linarith

/-- The main result, for fixed `d ≥ 2` and `β > 0`.

1. `C = e^β / Φ_d(β)`, where the average `Φ_d(β)` may be taken from any unit vector `x`.
2. Without a mask, `C` is the least upper bound of the totals over all numbers `n` of unit queries and keys,
   and the largest total for `n` lookups tends to `C` as `n → ∞`.
3. With a causal mask there is a number `B`, which may depend on `d` and `β` but not on `n`, such that for every
   `n ≥ 1` the largest total `S_n` exists and `|S_n - C log n| ≤ B`. No choice of unit queries and unit keys
   has a total above `C log n + B`, also after any reordering `π` of the keys, and some unit keys with
   `q_i = k_i` reach at least `C log n - B`.
4. `S_n / (C log n)` tends to `1` as `n → ∞`. -/
theorem causal_lookup_log_law (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    (∀ x : Vec d, ‖x‖ = 1 → capacityConst d β = Real.exp β / sphereMean β x) ∧
    IsLUB {t : ℝ | ∃ (n : ℕ) (q k : Fin n → Vec d),
      (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧ t = unmaskedTotal β q k} (capacityConst d β) ∧
    Tendsto (fun n : ℕ => unmaskedMax d β n) atTop (𝓝 (capacityConst d β)) ∧
    (∃ B : ℝ, ∀ n : ℕ, 1 ≤ n →
      IsGreatest (causalValues d β n) (causalMax d β n) ∧
      |causalMax d β n - capacityConst d β * Real.log n| ≤ B ∧
      (∀ q k : Fin n → Vec d, (∀ i, ‖q i‖ = 1) → (∀ i, ‖k i‖ = 1) →
        causalTotal β q k ≤ capacityConst d β * Real.log n + B ∧
        ∀ π : Equiv.Perm (Fin n),
          causalTotal β q (fun i => k (π i)) ≤ capacityConst d β * Real.log n + B) ∧
      ∃ k : Fin n → Vec d, (∀ i, ‖k i‖ = 1) ∧
        capacityConst d β * Real.log n - B ≤ causalTotal β k k) ∧
    Tendsto (fun n : ℕ => causalMax d β n / (capacityConst d β * Real.log n)) atTop (𝓝 1) := by
  have hd1 : 1 ≤ d := by omega
  have hC := capacityConst_pos hd1 hβ.le
  have hlow := tendsto_unmasked_lower hC
  obtain ⟨hlim, -, B, hB⟩ := sphere_asymptotics d hd β hβ
  refine ⟨fun x hx => by rw [sphereMean_eq_Phi hd1 β hx, capacityConst], ⟨?_, ?_⟩, ?_, ⟨B, fun n hn => ?_⟩, ?_⟩
  · rintro t ⟨n, q, k, hq, hk, rfl⟩
    exact unmaskedTotal_le hd1 hβ (fun i => (hq i).le) hk
  · intro b hb
    refine le_of_tendsto hlow ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨-, -, k, hk, h1⟩ := unmasked_capacity d hd β hβ n hn
    exact h1.trans (hb ⟨n, k, k, hk, hk, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨h1, -, k, hk, h2⟩ := unmasked_capacity d hd β hβ n hn
      exact h2.trans (h1.2 ⟨k, k, hk, hk, rfl⟩)
    · filter_upwards [eventually_ge_atTop 1] with n hn using (unmasked_capacity d hd β hβ n hn).2.1
  · obtain ⟨h1, h2, -, -, -, -⟩ := sphere_bounds d hd β hβ n hn
    obtain ⟨h3, h4⟩ := hB n hn
    have h5 : ∀ q k : Fin n → Vec d, (∀ i, ‖q i‖ = 1) → (∀ i, ‖k i‖ = 1) →
        causalTotal β q k ≤ capacityConst d β * Real.log n + B := fun q k hq hk => by
      have h6 := h2.2 ⟨q, k, hq, hk, rfl⟩
      linarith [(abs_le.1 h3).2]
    refine ⟨h2, h3, fun q k hq hk => ⟨h5 q k hq hk, fun π => h5 q _ hq fun i => hk (π i)⟩, ?_⟩
    obtain ⟨k, hk, h6⟩ := h1.1
    exact ⟨k, hk, by linarith [(abs_le.1 h4).1]⟩
  · have h1 := hlim.const_mul (1 / capacityConst d β)
    rw [one_div_mul_cancel hC.ne'] at h1
    refine h1.congr fun n => ?_
    rw [div_mul_div_comm, one_mul]

end CausalAttentionLookupCapacityLogLaw
