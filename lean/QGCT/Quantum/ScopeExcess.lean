module

public import QGCT.Quantum.ScopeSlots

/-!
# Accounting for reuse inside the retained circuit

A retained gate consumes one argument position or one anchor ticket.
The remaining uses are the excess. Nonanchors with positive excess
must become roots of separate trees.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

def intake := ∑ i, degree C Z.ordinary (.input i)

def demand (g : Fin C.size) :=
  degree C Z.ordinary (.gate g) + if g ∈ Z.Z then 1 else 0

def excess := ∑ g, (Z.demand g - 1)

def forks := univ.filter fun g => 2 ≤ Z.demand g

def sinks := Z.Z ∪ Z.forks

lemma demand_pos {g : Fin C.size} : 0 < Z.demand g ↔ g ∈ Z.retained := by
  by_cases hz : g ∈ Z.Z
  · simp [demand,hz,show g ∈ Z.retained from M.keep_seed hz]
  rw [demand,ite_eq_right hz,add_zero,degree_pos]
  constructor
  · rintro ⟨p,hp,he⟩
    exact Z.retained_earlier hp he
  intro hg
  obtain ⟨t,ht,hn,p,rfl,he⟩ := M.keep_next hg hz
  exact ⟨p,mem_sdiff.mpr ⟨ht,hn⟩,he⟩

lemma forks_card : Z.forks.card ≤ Z.excess := by
  calc
    _ = ∑ _ ∈ Z.forks, 1 := by simp
    _ ≤ ∑ g ∈ Z.forks, (Z.demand g - 1) := by
      exact sum_le_sum fun g h => Nat.le_sub_of_add_le (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

lemma sinks_card : Z.sinks.card ≤ Z.Z.card + Z.excess :=
  (card_union_le _ _).trans (Nat.add_le_add_left Z.forks_card _)

lemma sinks_subset : Z.sinks ⊆ Z.retained := by
  intro g hg
  rcases mem_union.mp hg with hz | h
  · exact M.keep_seed hz
  exact Z.demand_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp h).2)

lemma single_use {g : Fin C.size} (hg : g ∈ Z.retained) (hs : g ∉ Z.sinks) :
    degree C Z.ordinary (.gate g) = 1 := by
  have h := Z.demand_pos.mpr hg
  simp only [sinks,mem_union,forks,mem_filter,mem_univ,true_and,not_or] at hs
  rw [demand,ite_eq_right hs.1,add_zero] at h
  have h' := hs.2
  rw [demand,ite_eq_right hs.1,add_zero] at h'
  omega

theorem demand_sum :
    Z.excess + Z.retained.card = (∑ g, degree C Z.ordinary (.gate g)) + Z.Z.card := by
  have one (g : Fin C.size) :
      Z.demand g - 1 + (if g ∈ Z.retained then 1 else 0) = Z.demand g := by
    simp only [← Z.demand_pos]
    split <;> omega
  have h := sum_congr (s₁:=univ) rfl (fun g _ => one g)
  rw [sum_add_distrib] at h
  conv_rhs at h => unfold demand; rw [sum_add_distrib]
  simpa [excess,← sum_filter] using h

theorem gate_budget (hm : M.read.marked ⊆ Z.retained) :
    Z.intake + 2*M.S.card + Z.excess + Z.discarded.card ≤ C.size + Z.Z.card := by
  have h := slot_count C Z.ordinary
  have h' := Z.demand_sum
  have hd : Z.discarded.card + Z.retained.card = C.size := by
    simp [discarded]
  have ho : Z.ordinary.card + M.S.card = Z.retained.card := by
    rw [ordinary,← M.marked_card,card_sdiff_add_card_eq_card hm]
  unfold intake
  omega

end QGCT.Quantum.Scope.Masking.Anchors
