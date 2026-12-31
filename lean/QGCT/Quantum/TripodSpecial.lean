module

public import QGCT.Quantum.TripodFee

/-!
# Gate marks with the increased escape charge
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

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

open QGCT.Quantum.PinCut

open QGCT.Quantum.Pivotal (raw_gates)
lemma many_raw (hw : Wire.gate g ∈ incoming A)
    (hi : i ∈ omitted A) (hj : j ∈ omitted A) (ne : i ≠ j)
    (ei : Reads C i g) (ej : Reads C j g)
    (fi : 14 < charge A i) (fj : 14 < charge A j) : Wire.gate g ∈ special A := by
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
    have hv : charge A l ≤ 14 := by simp only [charge,ite_eq_left hp];split <;> decide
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
    (he : Tags A i w) (h : w ∈ parents C (.gate g)) (hf : 12 < charge A i) : PrivateMark A i g := by
  have hg : g ∈ outer A k t := by
    obtain ⟨r,hr,e⟩ := (mem_filter.mp hw).2
    exact Wire.gate.inj e ▸ hr
  have hd : i ∉ duplicate A := by
    intro d
    rw [charge,ite_eq_left d] at hf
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


include f hm hc in
lemma after_scarce (a : Lone A i g) (hj : j ∈ omitted A) (ne : j ≠ i)
    (he : Tags A j w) (hp : w ∈ parents C (.gate g)) :
    charge A j ≤ 4+11*(if g ∈ crowded A then 1 else 0) := by
  have ns : j ∉ scarce A := fun h => ne
    (Lone.unique (Pivotal.lonely f hm hc h he a.entry.1 hp) hm hc f a)
  cases w with
  | input l =>
    obtain rfl := raw_eq he
    have h := Pivotal.mem_crowded.mpr ⟨i,j,a,hj,ne.symm,hp⟩
    obtain ⟨r,nr,er⟩ := a.another hm hc f.toFrame ne.symm hp
    rw [ite_eq_left h]
    exact charge_shared ns (low (a.arm er nr f.toFrame)) ne.symm hp a.entry.2
  | gate d =>
    rcases he with ⟨_,he⟩|he
    · rw [Marks] at he
      rw [charge,ite_eq_left (Pivotal.multiple f hm hc a hj he.1 he.2 hp)]
      omega
    contradiction


end QGCT.Quantum.Tripod
