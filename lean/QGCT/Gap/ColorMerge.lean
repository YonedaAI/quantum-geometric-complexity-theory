module

public import QGCT.Gap.ColorLower

/-!
# Gathering a full layer of colors by free exchanges

An order-preserving union map into wire pools allows a direct
simulation of compare-exchange on sets of vertices. Each sweep
collects one union and preserves every vertex multiplicity.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V : Type} {G : V → V → Prop} {n d : ℕ}

structure Assembly (G : V → V → Prop) (S : Pool n) where
  state : Set V → Pool n
  mono : Monotone state
  union : ∀ A B, state (A ∪ B) = state A ∪ state B
  start : ∀ A, Stable G A → profileCost 2 (state A) ≤ 2
  last : Run (invariantRules n 2) {state ∅} {S} 1
  ready : Run (invariantRules n 2) {state Set.univ} {S} 0

namespace Assembly

variable {S : Pool n} (P : Assembly G S)

theorem merge (I J : Set V) :
    Run (invariantRules n 2) ({P.state I}+{P.state J})
      ({P.state (I ∪ J)}+{P.state (I ∩ J)}) 0 := by
  rw [P.union]
  have hh : P.state (I ∩ J) ⊆ P.state I ∩ P.state J :=
    Set.subset_inter (P.mono Set.inter_subset_left) (P.mono Set.inter_subset_right)
  exact visible_run _ ((exchange_run _ _).trans ((discard_run hh).left _))

theorem sweep (I : Set V) (A : Multiset (Set V)) :
    ∃ J B, B.card = A.card ∧
      (∀ v, v ∈ J ↔ v ∈ I ∨ 0 < mass (present v) A) ∧
      (∀ v, present v I + mass (present v) A = present v J + mass (present v) B) ∧
      Run (invariantRules n 2) ({P.state I} + A.map P.state) ({P.state J} + B.map P.state) 0 := by
  induction A using Multiset.induction_on generalizing I with
  | empty => exact ⟨I,0,rfl,by simp,fun _ => rfl,.refl _⟩
  | cons K A ih =>
    obtain ⟨J,B,hb,hj,he,hr⟩ := ih (I ∪ K)
    refine ⟨J,{I ∩ K} + B,?_,?_,?_,?_⟩
    · simp [hb]
    · intro v
      rw [hj,← Multiset.singleton_add,mass_add,mass_single,Set.mem_union]
      by_cases hk : v ∈ K <;> simp [present,hk]
    · intro v
      rw [← Multiset.singleton_add,mass_add,mass_add,mass_single,mass_single]
      have hu : present v I + present v K = present v (I ∪ K) + present v (I ∩ K) := by
        by_cases hi : v ∈ I <;> by_cases hk : v ∈ K <;> simp [present,hi,hk]
      specialize he v
      omega
    have hh := (P.merge I K).right (A.map P.state)
    rw [add_right_comm ({P.state (I ∪ K)} : Multiset (Pool n))] at hh
    have ht := hh.trans (hr.right _)
    rw [← Multiset.singleton_add,Multiset.map_add,Multiset.map_add,
      Multiset.map_singleton,Multiset.map_singleton,← add_assoc,add_comm ({P.state (I ∩ K)} :
      Multiset (Pool n)),← add_assoc]
    exact ht

theorem strip {A : Multiset (Set V)} (ha : 0 < A.card)
    (hc : ∀ v, d+1 ≤ mass (present v) A) :
    ∃ B : Multiset (Set V), B.card+1 = A.card ∧ (∀ v, d ≤ mass (present v) B) ∧
      Run (invariantRules n 2) (A.map P.state) ({S} + B.map P.state) 0 := by
  induction A using Multiset.induction_on with
  | empty => simp at ha
  | cons I A _ =>
    obtain ⟨J,B,hb,hj,he,hr⟩ := P.sweep I A
    rw [← Multiset.singleton_add] at hc ⊢
    simp only [mass_add,mass_single] at hc
    have hu : J = Set.univ := by
      apply Set.eq_univ_of_forall
      intro v
      rw [hj]
      by_cases h : v ∈ I
      · exact Or.inl h
      have := hc v
      rw [show present v I = 0 by simp [present,h]] at this
      right
      omega
    rw [hu] at hr he
    refine ⟨B,by simp [hb,add_comm],?_,?_⟩
    · intro v
      specialize he v
      specialize hc v
      rw [show present v Set.univ = 1 by simp [present]] at he
      omega
    rw [Multiset.map_add,Multiset.map_singleton]
    exact hr.trans (P.ready.right _)

end Assembly

end QGCT.Gap.Slices.Colors
