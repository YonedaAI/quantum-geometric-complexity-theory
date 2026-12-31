module

public import QGCT.Quantum.PivotalCrowded

/-!
# Excluding gates that read two omitted raw labels

The three credit units per excluded gate come from the two different
slot counts. An additional unshared reader contributes four units.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Pivotal

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l u : Fin (m*m)}
  {g h r s d t : Fin C.size} {w : Wire (m*m) C.size}

variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))

def available (A : Finset (Gain C (arcInputs m))) := Reclaim.room A \ crowded A

include f

lemma use_available (g) (hg : g ∈ reserved A) : ∃ k ∈ available A, Feeds C g k := by
  obtain ⟨k,hk,he⟩ := Reclaim.forward f g hg
  exact ⟨k,mem_sdiff.mpr ⟨hk,fun hh => no_gate hh he⟩,he⟩

lemma direct_available : (directSet A).card ≤ (available A).card+(Reclaim.merges A).card := by
  have he (g) (hg : g ∈ directSet A) := use_available f g (mem_union_left _ hg)
  refine (occupy _ _ he).trans ?_
  calc
    _ ≤ ∑ k ∈ available A, (1 + if 1 < (slots C (directSet A) k).card then 1 else 0) :=
      sum_le_sum fun k _ => by
        have := slot_bound (C:=C) (directSet A) k
        split <;> omega
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id]
      have hs : available A ⊆ (directSet A)ᶜ := fun _ h =>
        mem_compl.mpr (fun hh => mem_compl.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1 (mem_union_left _ hh))
      exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ hs)) _

lemma joint_available : (reserved A).card + (relay A).card ≤ 2*(available A).card := by
  have hd : Disjoint (reserved A) (relay A) :=
    (disjoint f).mono_right (filter_subset _ _)
  rw [← card_union_of_disjoint hd]
  have hu (g) (hg : g ∈ reserved A ∪ relay A) :
      ∃ k ∈ available A, Feeds C g k :=
    (mem_union.mp hg).elim (use_available f _) (fun h => by
      obtain ⟨k,hk,he⟩ := (mem_filter.mp h).2
      exact ⟨k,mem_sdiff.mpr ⟨hk,fun hh => no_gate hh he⟩,he⟩)
  exact (occupy _ _ hu).trans ((sum_le_sum fun k _ => slot_bound _ k).trans_eq
    (by simp [mul_comm]))

include hm hc in
theorem price :
    10*(selected A).card+4*((refund A).card+(duplicate A).card)+3*(spent A).card+
      3*(crowded A).card ≤ 3*C.size+(narrow A).card+(extra A).card := by
  have hd : 2*(selected A).card ≤ (directSet A).card := (independent f).count
  have hh : (available A).card+(crowded A).card = (Reclaim.room A).card :=
    card_sdiff_add_card_eq_card (crowded_room f hm hc)
  have := bonuses f hm hc
  have := reserved_count A
  have := Reclaim.partition f
  have := direct_available f
  have := joint_available f
  have := missing f
  omega

end QGCT.Quantum.Pivotal
