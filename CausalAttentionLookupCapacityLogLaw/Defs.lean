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
# Definitions

The same definitions as in `Challenge.lean`: the constant `C_d(β)` of the sphere, the lookup totals of a
softmax head with and without a causal mask, their largest values, and the minimal Gaussian energy of a set.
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

end CausalAttentionLookupCapacityLogLaw
