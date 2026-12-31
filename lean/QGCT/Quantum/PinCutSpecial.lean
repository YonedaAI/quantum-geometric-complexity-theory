module

public import QGCT.Quantum.PinCutFamily

/-!
# The few wires that require an additional allowance

A billable gate mark of weight above eight comes from a private reader unless the gate receives a shared direct exit. Outside the crowded and raw-only gates, two raw marks above ten can coexist only on nonexternal wires.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.Pivotal (raw_gates)

def special (A : Finset (Gain C (arcInputs m))) :=
  (incoming A \ externalWires A) ∪ raw_gates A ∪ (paid A).image Wire.gate ∪
    (clashes A).image Wire.gate

def priority (A : Finset (Gain C (arcInputs m))) (k t : ℕ) : Finset (Wire (m*m) C.size) :=
  ((spare A k t).biUnion (users C)).image Wire.gate

lemma raw_sub : raw_gates A ⊆ special A :=
  subset_union_right.trans (subset_union_left.trans subset_union_left)

include f hc in
lemma special_count (hm : 42 ≤ m) :
    (special A).card ≤ (leftovers A).card+2+(crowded A).card+(paid A).card+8*m := by
  have hs : externalWires A ⊆ incoming A := subset_union_left.trans subset_union_left
  have he : (incoming A \ externalWires A).card ≤ (leftovers A).card+2 := by
    have := card_sdiff_add_card_eq_card hs
    have := incoming_count A
    omega
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add he card_image_le))
      card_image_le)) (card_image_le.trans (clashes_count f hc hm)))

include f in
lemma priority_count (k t : ℕ) : (priority A k t).card ≤ (spare A k t).card := by
  refine card_image_le.trans (card_biUnion_le.trans ?_)
  have hu (g) (hg : g ∈ spare A k t) : (users C g).card ≤ 1 := by
    obtain ⟨i,a⟩ := Reclaim.arm f (mem_union_left _ (sub_supply (mem_filter.mp hg).1))
    exact card_le_one.mpr fun _ hx _ hy => a.unique (mem_users.mp hy) _ (mem_users.mp hx)
  simpa using sum_le_sum hu

lemma many_raw (hw : Wire.gate g ∈ incoming A)
    (hi : i ∈ omitted A) (hj : j ∈ omitted A) (ne : i ≠ j)
    (ei : Reads C i g) (ej : Reads C j g)
    (fi : 10 < fee A i) (fj : 10 < fee A j) : Wire.gate g ∈ special A := by
  by_cases he : Wire.gate g ∈ externalWires A
  swap
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hw,he⟩)))
  by_cases hd : g ∈ crowded A
  · exact raw_sub (mem_image_of_mem _ hd)
  have only (l) (el : Reads C l g) : l = i ∨ l = j :=
    (other ei ej (fun h => ne (Wire.input.inj h)) el).imp Wire.input.inj Wire.input.inj
  have hn : g ∉ reserved A := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨l,hl,el⟩ := mem_first.mp h
      rcases only _ el with rfl|rfl
      · exact (info hi).2.1 hl
      exact (info hj).2.1 hl
    obtain ⟨l,hl,al⟩ := mem_bonus.mp h
    have hs : Stem A l := al.2.2.resolve_right fun h => ne ((h _ ei).symm.trans (h _ ej))
    have hp : l ∈ premium A := mem_premium.mpr ⟨mem_refund.mpr ⟨hl,g,al⟩,.inl hs⟩
    have hv : fee A l ≤ 10 := by simp only [fee,ite_eq_left hp];split <;> decide
    rcases only _ al.1.reads with rfl|rfl <;> omega
  have ns : g ∉ spent A := fun h => (mem_sdiff.mp he).2 (gate_inside.mpr (spent_sub _ h))
  have ha : g ∈ available A := mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_compl.mpr hn,ns⟩,hd⟩
  have hp : g ∈ paid A := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha,?_⟩,hw⟩
    intro r er
    rcases other ei ej (fun h => ne (Wire.input.inj h)) er with h|h <;> contradiction
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp))

lemma gate_private (hw : Wire.gate g ∈ billable A k t)
    (hn : Wire.gate g ∉ priority A k t) (hi : i ∈ omitted A)
    (he : Tags A i w) (h : w ∈ parents C (.gate g)) (hf : 8 < fee A i) : PrivateMark A i g := by
  have hg : g ∈ outer A k t := by
    obtain ⟨r,hr,e⟩ := (mem_filter.mp hw).2
    exact Wire.gate.inj e ▸ hr
  have hd : i ∉ duplicate A := by
    intro d
    rw [fee,ite_eq_left d] at hf
    omega
  cases w with
  | input j => exact False.elim ((mem_filter.mp (mem_filter.mp hw).1).2 j h)
  | gate r =>
    rcases he with ⟨_,he⟩|he
    swap
    · contradiction
    rw [Marks] at he
    refine ⟨mem_filter.mpr ⟨hi,he.1,hd⟩,r,he.2,?_,h⟩
    intro hr
    have sp : r ∈ spare A k t := mem_filter.mpr
      ⟨mem_supply.mpr ⟨hr,g,hg,h⟩,i,hi,he⟩
    exact hn (mem_image_of_mem _ (mem_biUnion.mpr ⟨r,sp,mem_users.mpr h⟩))

end QGCT.Quantum.PinCut
