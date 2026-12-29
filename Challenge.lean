/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# A causal mask raises the lookup capacity of a normalized attention head by a factor `log n`

A softmax attention head has queries `q_1, …, q_n` and keys `k_1, …, k_n` in `ℝ^d` and a fixed inverse
temperature `β > 0`. Query `i` should put its softmax weight on key `i`. Under a causal mask it sees the keys
`1, …, i` only. The total correct weight is the sum over `i` of the weight that query `i` puts on key `i`.
Unless something else is said, queries and keys are unit vectors, `d ≥ 2`, `β > 0` and `n ≥ 1`. The constant
is `C = C_d(β) = e^β / Φ_d(β)`, where `Φ_d(β)` is the average of `e^{β⟨x, y⟩}` over unit vectors `y`.

* `causal_lookup_log_law`: the main result. The least upper bound of the total without a mask is `C`, and
  with a causal mask the largest total is `C log n + O(1)`, where the `O(1)` depends on `d` and `β`.
* `sphere_mean_constant`: the average that defines `Φ_d(β)` is the same for every unit vector `x`.
* `unmasked_capacity`: without a mask no total exceeds `C`, and for large `n` some totals with `q_i = k_i` come
  close to `C`.
* `sphere_bounds`, `sphere_asymptotics`: Theorem 1, the explicit bounds and the limits.
* `convex_bounds`, `convex_asymptotics`: Theorem 2, for squared-distance scores and queries and keys in a
  nonempty compact convex set. Here every dimension `d` is allowed.
* `context_length_limit`: Corollary 3, a limit on `n` when the average correct weight is at least `1 - ε`,
  for `0 ≤ ε < 1`.
* `key_biases`: Proposition 4. Scores with a bias `c j` on key `j` bring the total close to `n` for large `c`.
  Here every `d` and `n` is allowed.
* `additive_term_one_fails`: an example with `d = 2`, `β = 20`, `n = 150` and a total above `1 + C log n`.

In the comments positions are counted from `1` except in the 150-key example, which explicitly starts at `0`.
In Lean they are elements of `Fin n`, counted from `0`.

The proofs in this file are placeholders.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace CausalAttentionLookupCapacityLogLaw

/-! ## The sphere and the constant `C` -/

/-- The space `ℝ^d` with the Euclidean norm `‖·‖` and the inner product `inner ℝ x y = ⟨x, y⟩`. -/
abbrev Vec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The uniform probability measure on the unit sphere of `ℝ^d`, for `d ≥ 1`: the surface measure that comes
from Lebesgue measure, divided by its total mass. -/
def uniformSphere (d : ℕ) : Measure (Metric.sphere (0 : Vec d) 1) :=
  ((volume : Measure (Vec d)).toSphere Set.univ)⁻¹ • (volume : Measure (Vec d)).toSphere

/-- The average of `e^{β⟨x, y⟩}` over a uniform unit vector `y`, for a fixed vector `x`. -/
def sphereMean {d : ℕ} (β : ℝ) (x : Vec d) : ℝ :=
  ∫ y, Real.exp (β * inner ℝ x (y : Vec d)) ∂(uniformSphere d)

/-- `Φ_d(β)`, the average of `e^{β⟨x, y⟩}` over unit vectors. By `sphere_mean_constant` the average over `y`
alone is the same for every unit vector `x`, so averaging over `x` too only avoids the choice of an `x`. -/
def Phi (d : ℕ) (β : ℝ) : ℝ := ∫ x, sphereMean β (x : Vec d) ∂(uniformSphere d)

/-- The constant `C = C_d(β) = e^β / Φ_d(β)`. -/
def capacityConst (d : ℕ) (β : ℝ) : ℝ := Real.exp β / Phi d β

/-- The explicit additive term `B(d, β) = 1 + C_d(β) (2β + d/4)`. -/
def additiveConst (d : ℕ) (β : ℝ) : ℝ := 1 + capacityConst d β * (2 * β + (d : ℝ) / 4)

/-! ## Lookup totals for the scores `β⟨q_i, k_j⟩` -/

/-- The total correct weight `T_n` of a causally masked head: the sum over `i` of the softmax weight
`e^{β⟨q_i, k_i⟩} / ∑_{j ≤ i} e^{β⟨q_i, k_j⟩}` that query `i` puts on key `i`. Query `i` sees the keys up to and
including position `i`. -/
def causalTotal {d n : ℕ} (β : ℝ) (q k : Fin n → Vec d) : ℝ :=
  ∑ i, Real.exp (β * inner ℝ (q i) (k i)) / ∑ j ∈ Finset.Iic i, Real.exp (β * inner ℝ (q i) (k j))

/-- The total correct weight of a head without a mask: every query sees all `n` keys. -/
def unmaskedTotal {d n : ℕ} (β : ℝ) (q k : Fin n → Vec d) : ℝ :=
  ∑ i, Real.exp (β * inner ℝ (q i) (k i)) / ∑ j, Real.exp (β * inner ℝ (q i) (k j))

/-- All totals of a causally masked head with `n` unit queries and `n` unit keys. No relation between the
queries and the keys is assumed. -/
def causalValues (d : ℕ) (β : ℝ) (n : ℕ) : Set ℝ :=
  {t | ∃ q k : Fin n → Vec d, (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧ t = causalTotal β q k}

/-- All totals of a causally masked head with `n` unit keys in which every query equals its key. -/
def tiedValues (d : ℕ) (β : ℝ) (n : ℕ) : Set ℝ :=
  {t | ∃ k : Fin n → Vec d, (∀ i, ‖k i‖ = 1) ∧ t = causalTotal β k k}

/-- All totals of a head without a mask, with `n` unit queries and `n` unit keys. -/
def unmaskedValues (d : ℕ) (β : ℝ) (n : ℕ) : Set ℝ :=
  {t | ∃ q k : Fin n → Vec d, (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧ t = unmaskedTotal β q k}

/-- `S_n(d, β)`, the largest total of a causally masked head with unit queries and keys. It is written as a
supremum; `causal_lookup_log_law` states that it is a maximum for `d ≥ 2`, `β > 0` and `n ≥ 1`. -/
def causalMax (d : ℕ) (β : ℝ) (n : ℕ) : ℝ := sSup (causalValues d β n)

/-- `S_n^=(d, β)`, the largest total of a causally masked head with unit keys when every query equals its key.
It is written as a supremum; `sphere_bounds` states that it is a maximum for `d ≥ 2`, `β > 0` and `n ≥ 1`. -/
def tiedMax (d : ℕ) (β : ℝ) (n : ℕ) : ℝ := sSup (tiedValues d β n)

/-- The largest total without a mask, for unit queries and keys. It is written as a supremum;
`unmasked_capacity` states that it is a maximum for `d ≥ 2`, `β > 0` and `n ≥ 1`. -/
def unmaskedMax (d : ℕ) (β : ℝ) (n : ℕ) : ℝ := sSup (unmaskedValues d β n)

/-- The total of a causally masked head whose scores are `β⟨q_i, k_j⟩ + c j`, with positions `j = 1, …, n`. In
Lean `j` is counted from `0`, so the bias is `c (j + 1)`. -/
def biasedTotal {d n : ℕ} (β c : ℝ) (q k : Fin n → Vec d) : ℝ :=
  ∑ i, Real.exp (β * inner ℝ (q i) (k i) + c * ((i : ℕ) + 1)) /
    ∑ j ∈ Finset.Iic i, Real.exp (β * inner ℝ (q i) (k j) + c * ((j : ℕ) + 1))

/-! ## Squared-distance scores on a set `X` -/

/-- The Gaussian kernel `e^{-(β/2)|x - y|²}`. -/
def gaussKernel {d : ℕ} (β : ℝ) (x y : Vec d) : ℝ := Real.exp (-(β / 2) * ‖x - y‖ ^ 2)

/-- The total correct weight of a causally masked head whose scores are `-(β/2)|q_i - k_j|²`. -/
def distTotal {d n : ℕ} (β : ℝ) (q k : Fin n → Vec d) : ℝ :=
  ∑ i, gaussKernel β (q i) (k i) / ∑ j ∈ Finset.Iic i, gaussKernel β (q i) (k j)

/-- All totals `distTotal β q k` with `n` queries and `n` keys in `X`. -/
def distValues {d : ℕ} (β : ℝ) (X : Set (Vec d)) (n : ℕ) : Set ℝ :=
  {t | ∃ q k : Fin n → Vec d, (∀ i, q i ∈ X) ∧ (∀ i, k i ∈ X) ∧ t = distTotal β q k}

/-- All totals `distTotal β k k` with `n` keys in `X`, where every query equals its key. -/
def tiedDistValues {d : ℕ} (β : ℝ) (X : Set (Vec d)) (n : ℕ) : Set ℝ :=
  {t | ∃ k : Fin n → Vec d, (∀ i, k i ∈ X) ∧ t = distTotal β k k}

/-- `S_n(X)`, the largest total for queries and keys in `X`. It is written as a supremum; `convex_bounds`
states that it is a maximum for nonempty compact convex `X`, `β > 0` and `n ≥ 1`. -/
def distMax {d : ℕ} (β : ℝ) (X : Set (Vec d)) (n : ℕ) : ℝ := sSup (distValues β X n)

/-- `S_n^=(X)`, the largest total for keys in `X` when every query equals its key. It is written as a supremum;
`convex_bounds` states that it is a maximum for nonempty compact convex `X`, `β > 0` and `n ≥ 1`. -/
def tiedDistMax {d : ℕ} (β : ℝ) (X : Set (Vec d)) (n : ℕ) : ℝ := sSup (tiedDistValues β X n)

/-- The energy `∬ e^{-(β/2)|x - y|²} dμ(x) dμ(y)` of a measure `μ`. -/
def energy {d : ℕ} (β : ℝ) (μ : Measure (Vec d)) : ℝ := ∫ x, ∫ y, gaussKernel β x y ∂μ ∂μ

/-- The energies of all Borel probability measures on `X`, that is, of all Borel probability measures on `ℝ^d`
that give the complement of `X` mass `0`. -/
def energyValues {d : ℕ} (β : ℝ) (X : Set (Vec d)) : Set ℝ :=
  {e | ∃ μ : Measure (Vec d), IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ e = energy β μ}

/-- `E(X)`, the minimal energy of a Borel probability measure on `X`. It is written as an infimum;
`convex_bounds` states that it is a minimum for nonempty compact convex `X` and `β > 0`. -/
def minEnergy {d : ℕ} (β : ℝ) (X : Set (Vec d)) : ℝ := sInf (energyValues β X)

/-! ## The main result -/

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
  sorry

/-! ## The constant, and the head without a mask -/

/-- For `d ≥ 2` and `β > 0`, the average of `e^{β⟨x, y⟩}` over a uniform unit vector `y` is `Φ_d(β)` for every
unit vector `x`. -/
theorem sphere_mean_constant (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) (x : Vec d) (hx : ‖x‖ = 1) :
    sphereMean β x = Phi d β := by
  sorry

/-- The head without a mask, for `d ≥ 2`, `β > 0` and `n ≥ 1`. The largest total for unit queries and keys
exists and is at most `C`. Some unit keys with `q_i = k_i` have a total of at least `n / (1 + (n - 1)/C)`. -/
theorem unmasked_capacity (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest (unmaskedValues d β n) (unmaskedMax d β n) ∧
    unmaskedMax d β n ≤ capacityConst d β ∧
    ∃ k : Fin n → Vec d, (∀ i, ‖k i‖ = 1) ∧
      (n : ℝ) / (1 + ((n : ℝ) - 1) / capacityConst d β) ≤ unmaskedTotal β k k := by
  sorry

/-! ## Theorem 1: the sphere -/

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
  sorry

/-- Theorem 1, the consequences. For fixed `d ≥ 2` and `β > 0`, both `S_n / log n` and `S_n^= / log n` tend to
`C` as `n → ∞`, and one number `B` bounds both `|S_n - C log n|` and `|S_n^= - C log n|` for all `n ≥ 1`. -/
theorem sphere_asymptotics (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => causalMax d β n / Real.log n) atTop (𝓝 (capacityConst d β)) ∧
    Tendsto (fun n : ℕ => tiedMax d β n / Real.log n) atTop (𝓝 (capacityConst d β)) ∧
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n →
      |causalMax d β n - capacityConst d β * Real.log n| ≤ B ∧
      |tiedMax d β n - capacityConst d β * Real.log n| ≤ B := by
  sorry

/-! ## Theorem 2: compact convex sets -/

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
  sorry

/-- Theorem 2, the consequence. For a fixed nonempty compact convex set `X` and fixed `β > 0`, one number `B`
bounds both `|S_n(X) - log(n)/E(X)|` and `|S_n^=(X) - log(n)/E(X)|` for all `n ≥ 1`. -/
theorem convex_asymptotics (d : ℕ) (β : ℝ) (hβ : 0 < β) (X : Set (Vec d)) (hne : X.Nonempty)
    (hcomp : IsCompact X) (hconv : Convex ℝ X) :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n →
      |distMax β X n - Real.log n / minEnergy β X| ≤ B ∧
      |tiedDistMax β X n - Real.log n / minEnergy β X| ≤ B := by
  sorry

/-! ## Corollary 3: context length -/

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
  sorry

/-! ## Proposition 4: key biases -/

/-- Proposition 4. Let `β > 0`, and let the scores be `β⟨q_i, k_j⟩ + c j`. For every `c > 0` and all unit queries
and keys, the total lies between `n / (1 + e^{2β}/(e^c - 1))` and `n`. The lower bound tends to `n` as `c → ∞`, and
so does the total for any fixed unit queries and keys. -/
theorem key_biases (d : ℕ) (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    (∀ c : ℝ, 0 < c → ∀ q k : Fin n → Vec d, (∀ i, ‖q i‖ = 1) → (∀ i, ‖k i‖ = 1) →
      (n : ℝ) / (1 + Real.exp (2 * β) / (Real.exp c - 1)) ≤ biasedTotal β c q k ∧
      biasedTotal β c q k ≤ n) ∧
    Tendsto (fun c : ℝ => (n : ℝ) / (1 + Real.exp (2 * β) / (Real.exp c - 1))) atTop (𝓝 (n : ℝ)) ∧
    ∀ q k : Fin n → Vec d, (∀ i, ‖q i‖ = 1) → (∀ i, ‖k i‖ = 1) →
      Tendsto (fun c : ℝ => biasedTotal β c q k) atTop (𝓝 (n : ℝ)) := by
  sorry

/-! ## The additive term cannot be `1` -/

/-- For `d = 2`, `β = 20` and `n = 150`, take the keys at the angles `4i/149`, `i = 0, …, 149`, and each query one
radian ahead of its key. All these vectors are unit vectors. Their total is `57.092` and `1 + C log n` is `56.810`,
both up to an error below `0.001`, so the total is larger than `1 + C log n`. -/
theorem additive_term_one_fails :
    ∃ q k : Fin 150 → Vec 2,
      (∀ i, k i = !₂[Real.cos (4 * (i : ℕ) / 149), Real.sin (4 * (i : ℕ) / 149)]) ∧
      (∀ i, q i = !₂[Real.cos (4 * (i : ℕ) / 149 + 1), Real.sin (4 * (i : ℕ) / 149 + 1)]) ∧
      (∀ i, ‖q i‖ = 1) ∧ (∀ i, ‖k i‖ = 1) ∧
      |causalTotal 20 q k - 57.092| < 0.001 ∧
      |1 + capacityConst 2 20 * Real.log 150 - 56.810| < 0.001 ∧
      1 + capacityConst 2 20 * Real.log 150 < causalTotal 20 q k := by
  sorry

end CausalAttentionLookupCapacityLogLaw
