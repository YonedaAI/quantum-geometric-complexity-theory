module

public import QGCT.Quantum.ReclaimReserved

/-!
# The four-gate credit in the scaled slot estimate

Use the original direct readers in the first packing of slots, and
all reserved readers in the second. Extra readers can make other
merges that need no special treatment. The cost of every missing
original merge is charged only to an entering wire with no raw child
or to an extra fixed gate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l : Fin (m*m)}
  {g h r s : Fin C.size} {w : Wire (m*m) C.size}

variable (f : Rigid A)
include f

lemma direct_count : (directSet A).card ≤ (room A).card+(merges A).card := by
  have he (g) (hg : g ∈ directSet A) := forward f g (mem_union_left _ hg)
  refine (occupy _ _ he).trans ?_
  calc
    _ ≤ ∑ k ∈ room A, (1 + if 1 < (slots C (directSet A) k).card then 1 else 0) :=
      sum_le_sum fun k _ => by
        have := slot_bound (C:=C) (directSet A) k
        split <;> omega
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id]
      have hs : room A ⊆ (directSet A)ᶜ := fun _ h =>
        mem_compl.mpr (fun hh => mem_compl.mp (mem_sdiff.mp h).1 (mem_union_left _ hh))
      exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ hs)) _

lemma joint_count : (reserved A).card + (relay A).card ≤ 2*(room A).card := by
  have hd : Disjoint (reserved A) (relay A) :=
    (disjoint f).mono_right (filter_subset _ _)
  rw [← card_union_of_disjoint hd]
  have hu (g) (hg : g ∈ reserved A ∪ relay A) :
      ∃ k ∈ room A, Feeds C g k :=
    (mem_union.mp hg).elim (forward f _) (fun h => (mem_filter.mp h).2)
  exact (occupy _ _ hu).trans ((sum_le_sum fun k _ => slot_bound _ k).trans_eq
    (by simp [mul_comm]))

lemma missing :
    (merges A).card ≤ (relay A).card+(narrow A).card+(extra A).card := by
  let U := merges A \ relay A
  have h₁ : (U \ extra A).card ≤ (narrow A).card := by
    apply card_le_card_of_injOn Wire.gate _ (fun _ _ _ _ h => Wire.gate.inj h)
    intro h hh
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hh
    obtain ⟨hm,he⟩ := mem_sdiff.mp hu
    obtain ⟨k,hk,ek⟩ := forward_both f hm
    have hp : k ∈ spent A := Classical.byContradiction fun hb =>
      he (mem_filter.mpr ⟨hm,k,mem_sdiff.mpr ⟨hk,hb⟩,ek⟩)
    obtain ⟨g,hg⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (mem_filter.mp hm).2)
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
    obtain ⟨i,hi,e⟩ := mem_first.mp h₁
    have hh' := ((retained hi).open2 e h₂).outside
    exact narrow_of_two (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨k,spent_sub _ hp,ek⟩,
      fun ht => hn (mem_sdiff.mpr ⟨gate_inside.mp ht,hh'⟩)⟩) (mem_filter.mp hm).2
  have h₂ : U.card ≤ (U \ extra A).card+(extra A).card := card_le_card_sdiff_add_card
  have h₃ : (merges A).card ≤ U.card+(relay A).card := card_le_card_sdiff_add_card
  omega

theorem price (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    10*(selected A).card+4*(refund A).card+3*(spent A).card ≤
      3*C.size+(narrow A).card+(extra A).card := by
  have hd : 2*(selected A).card ≤ (directSet A).card := (independent f).count
  have := bonus_count hm hc A
  have := reserved_count A
  have := partition f
  have := direct_count f
  have := joint_count f
  have := missing f
  omega

end QGCT.Quantum.Reclaim
