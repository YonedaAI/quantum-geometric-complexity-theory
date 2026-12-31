module

public import QGCT.Quantum.PortsExposure

/-!
# What can enter the paid gates

No direct reader output needs a paid slot. A merge that has no
exit outside the readers and the paid gates contributes either one
of the independently fixed wires or an entering wire. This suffices
to recover the cost of reserving the paid gates in the slot count.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Ports

variable {n : ℕ} {C : Circuit signature n 1} {E X : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h k r s : Fin C.size}

open QGCT.Quantum.Frontier

def remainingGates (A : Finset (Gain C E)) (X : Finset (Fin n)) :=
  (first C X)ᶜ \ spent A

def escaping (A : Finset (Gain C E)) (X : Finset (Fin n)) :=
  (next C X).filter fun h => ∃ k ∈ remainingGates A X, Feeds C h k

namespace Independent

variable (f : Independent A X)
include f

lemma partition :
    (first C X).card + (remainingGates A X).card+(spent A).card = C.size := by
  have hs : spent A ⊆ (first C X)ᶜ := by
    intro g hg
    apply mem_compl.mpr
    exact fun h => (f.clean h).outside hg
  have he := card_add_card_compl (first C X)
  rw [Fintype.card_fin] at he
  rw [add_assoc,remainingGates,card_sdiff_add_card_eq_card hs,he]

lemma direct_forward (g) (hg : g ∈ first C X) :
    ∃ k ∈ remainingGates A X, Feeds C g k := by
  obtain ⟨i,hi,ei⟩ := mem_first.mp hg
  obtain ⟨k,hk,e⟩ := f.forward g hg
  exact ⟨k,mem_sdiff.mpr ⟨hk,((f.stem _ hi).open2 ei e).outside⟩,e⟩

lemma direct_count :
    (first C X).card ≤ (remainingGates A X).card+(next C X).card := by
  refine (occupy _ _ f.direct_forward).trans ?_
  calc
    _ ≤ ∑ k ∈ remainingGates A X, (1 + if 1 < (slots C (first C X) k).card then 1 else 0) :=
      sum_le_sum fun k _ => by
        have := slot_bound (C:=C) (first C X) k
        split <;> omega
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id]
      exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ sdiff_subset)) _

lemma joint_count :
    (first C X).card + (escaping A X).card ≤ 2*(remainingGates A X).card := by
  have hd : Disjoint (first C X) (escaping A X) :=
    disjoint_left.mpr fun _ hg hm => mem_compl.mp (mem_filter.mp (mem_filter.mp hm).1).1 hg
  rw [← card_union_of_disjoint hd]
  have hu (g) (hg : g ∈ first C X ∪ escaping A X) :
      ∃ k ∈ remainingGates A X, Feeds C g k :=
    (mem_union.mp hg).elim (f.direct_forward _) (fun h => (mem_filter.mp h).2)
  exact (occupy _ _ hu).trans ((sum_le_sum fun k _ => slot_bound _ k).trans_eq
    (by simp [mul_comm]))

lemma missing :
    (next C X).card ≤ (escaping A X).card+(externalWires A).card+(extra A).card := by
  let U := next C X \ escaping A X
  have h₁ : (U \ extra A).card ≤ (externalWires A).card := by
    apply card_le_card_of_injOn Wire.gate _ (fun _ _ _ _ h => Wire.gate.inj h)
    intro h hh
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hh
    obtain ⟨hm,he⟩ := mem_sdiff.mp hu
    obtain ⟨k,hk,ek⟩ := f.forward_both h hm
    have hp : k ∈ spent A := Classical.byContradiction fun hb =>
      he (mem_filter.mpr ⟨hm,k,mem_sdiff.mpr ⟨hk,hb⟩,ek⟩)
    obtain ⟨g,hg⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (mem_filter.mp hm).2)
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
    obtain ⟨i,hi,e⟩ := mem_first.mp h₁
    have hh' := ((f.stem _ hi).open2 e h₂).outside
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨k,spent_sub _ hp,ek⟩,
      fun ht => hn (mem_sdiff.mpr ⟨gate_inside.mp ht,hh'⟩)⟩
  have h₂ : U.card ≤ (U \ extra A).card+(extra A).card := card_le_card_sdiff_add_card
  have h₃ : (next C X).card ≤ U.card+(escaping A X).card := card_le_card_sdiff_add_card
  omega

theorem reserved_price :
    10*X.card+3*(spent A).card ≤ 3*C.size+(externalWires A).card+(extra A).card := by
  have := f.partition
  have := f.direct_count
  have := f.joint_count
  have := f.missing
  have := f.count
  omega

end Independent

end QGCT.Quantum.Ports
