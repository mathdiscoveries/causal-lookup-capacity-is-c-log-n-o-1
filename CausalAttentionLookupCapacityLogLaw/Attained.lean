/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalAttentionLookupCapacityLogLaw.Basic
public import Mathlib.Topology.Order.Compact

/-!
# The maxima exist

For `n` positions the totals are continuous functions of the queries and keys, which range over a nonempty compact
set: `n` queries and `n` keys on the unit sphere of `ℝ^d` with `d ≥ 1`, or in a nonempty compact set `X`.
-/

@[expose] public section

namespace CausalAttentionLookupCapacityLogLaw

variable {d n : ℕ} {β : ℝ}

theorem continuous_causalTotal :
    Continuous fun p : (Fin n → Vec d) × (Fin n → Vec d) => causalTotal β p.1 p.2 := by
  unfold causalTotal
  refine continuous_finsetSum _ fun i _ => Continuous.div (by fun_prop)
    (continuous_finsetSum _ fun j _ => by fun_prop) fun p => ?_
  exact (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_Iic.2 le_rfl⟩).ne'

theorem continuous_unmaskedTotal :
    Continuous fun p : (Fin n → Vec d) × (Fin n → Vec d) => unmaskedTotal β p.1 p.2 := by
  unfold unmaskedTotal
  refine continuous_finsetSum _ fun i _ => Continuous.div (by fun_prop)
    (continuous_finsetSum _ fun j _ => by fun_prop) fun p => ?_
  exact (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne'

theorem continuous_distTotal :
    Continuous fun p : (Fin n → Vec d) × (Fin n → Vec d) => distTotal β p.1 p.2 := by
  unfold distTotal gaussKernel
  refine continuous_finsetSum _ fun i _ => Continuous.div (by fun_prop)
    (continuous_finsetSum _ fun j _ => by fun_prop) fun p => ?_
  exact (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_Iic.2 le_rfl⟩).ne'

/-- Separate queries and keys in one nonempty compact set. -/
theorem isGreatest_separate {X : Set (Vec d)} (hX : IsCompact X) (hne : X.Nonempty)
    {f : (Fin n → Vec d) → (Fin n → Vec d) → ℝ}
    (hf : Continuous fun p : (Fin n → Vec d) × (Fin n → Vec d) => f p.1 p.2) :
    IsGreatest {t | ∃ q k : Fin n → Vec d, (∀ i, q i ∈ X) ∧ (∀ i, k i ∈ X) ∧ t = f q k}
      (sSup {t | ∃ q k : Fin n → Vec d, (∀ i, q i ∈ X) ∧ (∀ i, k i ∈ X) ∧ t = f q k}) := by
  obtain ⟨x, hx⟩ := hne
  have h1 : IsCompact (Set.univ.pi fun _ : Fin n => X) := isCompact_univ_pi fun _ => hX
  have h2 : {t | ∃ q k : Fin n → Vec d, (∀ i, q i ∈ X) ∧ (∀ i, k i ∈ X) ∧ t = f q k}
      = (fun p : (Fin n → Vec d) × (Fin n → Vec d) => f p.1 p.2) ''
        ((Set.univ.pi fun _ : Fin n => X) ×ˢ (Set.univ.pi fun _ : Fin n => X)) := by
    ext t
    constructor
    · rintro ⟨q, k, hq, hk, rfl⟩
      exact ⟨(q, k), ⟨fun i _ => hq i, fun i _ => hk i⟩, rfl⟩
    · rintro ⟨⟨q, k⟩, ⟨hq, hk⟩, rfl⟩
      exact ⟨q, k, fun i => hq i (Set.mem_univ i), fun i => hk i (Set.mem_univ i), rfl⟩
  rw [h2]
  exact ((h1.prod h1).image hf).isGreatest_sSup
    ⟨_, (fun _ => x, fun _ => x), ⟨fun _ _ => hx, fun _ _ => hx⟩, rfl⟩

/-- Every query equal to its key. -/
theorem isGreatest_tied {X : Set (Vec d)} (hX : IsCompact X) (hne : X.Nonempty)
    {f : (Fin n → Vec d) → (Fin n → Vec d) → ℝ}
    (hf : Continuous fun p : (Fin n → Vec d) × (Fin n → Vec d) => f p.1 p.2) :
    IsGreatest {t | ∃ k : Fin n → Vec d, (∀ i, k i ∈ X) ∧ t = f k k}
      (sSup {t | ∃ k : Fin n → Vec d, (∀ i, k i ∈ X) ∧ t = f k k}) := by
  obtain ⟨x, hx⟩ := hne
  have h1 : IsCompact (Set.univ.pi fun _ : Fin n => X) := isCompact_univ_pi fun _ => hX
  have h2 : {t | ∃ k : Fin n → Vec d, (∀ i, k i ∈ X) ∧ t = f k k}
      = (fun k : Fin n → Vec d => f k k) '' (Set.univ.pi fun _ : Fin n => X) := by
    ext t
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, fun i _ => hk i, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, fun i => hk i (Set.mem_univ i), rfl⟩
  rw [h2]
  exact (h1.image (hf.comp (continuous_id.prodMk continuous_id))).isGreatest_sSup
    ⟨_, fun _ => x, fun _ _ => hx, rfl⟩

theorem isCompact_unit : IsCompact {x : Vec d | ‖x‖ = 1} := by
  have h : {x : Vec d | ‖x‖ = 1} = Metric.sphere (0 : Vec d) 1 := by
    ext x
    simp
  rw [h]
  exact isCompact_sphere _ _

theorem isGreatest_causalMax (hd : 1 ≤ d) : IsGreatest (causalValues d β n) (causalMax d β n) :=
  isGreatest_separate isCompact_unit (exists_unit hd) continuous_causalTotal

theorem isGreatest_tiedMax (hd : 1 ≤ d) : IsGreatest (tiedValues d β n) (tiedMax d β n) :=
  isGreatest_tied isCompact_unit (exists_unit hd) continuous_causalTotal

theorem isGreatest_unmaskedMax (hd : 1 ≤ d) : IsGreatest (unmaskedValues d β n) (unmaskedMax d β n) :=
  isGreatest_separate isCompact_unit (exists_unit hd) continuous_unmaskedTotal

theorem isGreatest_distMax {X : Set (Vec d)} (hX : IsCompact X) (hne : X.Nonempty) :
    IsGreatest (distValues β X n) (distMax β X n) :=
  isGreatest_separate hX hne continuous_distTotal

theorem isGreatest_tiedDistMax {X : Set (Vec d)} (hX : IsCompact X) (hne : X.Nonempty) :
    IsGreatest (tiedDistValues β X n) (tiedDistMax β X n) :=
  isGreatest_tied hX hne continuous_distTotal

end CausalAttentionLookupCapacityLogLaw
