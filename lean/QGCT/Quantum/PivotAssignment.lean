module

public import QGCT.Quantum.PivotPrivacy

/-!
# Assigning distinct pivots for simultaneous elimination

Prefer the last private reader. In a repeated pair, orient the common
readers by the order of the two input indices. One variable uses the
earliest joint reader, the other uses the latest. This gives different
pivots independently of any choices made by the other variables.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Triples

variable {n k : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {f : BooleanFunction n} {i j : Fin n} {g q r : Fin C.size}

def Extreme (C : Circuit signature n 1) (i j : Fin n) (g : Fin C.size) : Prop :=
  (i < j → ∀ a ∈ joint C i j, g ≤ a) ∧ (j < i → ∀ a ∈ joint C i j, a ≤ g)

/-- The second direct read in a paired certificate repeats the pivot's
other raw input. Its order relative to the pivot is immaterial. -/
structure Assigned (C : Circuit signature n 1) (i : Fin n) where
  gate : Fin C.size
  bit : Bool
  set : Finset (Fin C.size)
  triple : Triple C i bit set
  main : gate ∈ set
  direct : Wire.input i ∈ args C gate
  role : ∀ g ∈ set, Wire.input i ∈ args C g ∨ Wire.gate gate ∈ args C g
  partner : ∀ j, Wire.input j ∈ args C gate → i ≠ j →
    Extreme C i j gate ∧ ∃ q ∈ set, q ≠ gate ∧ q ∈ joint C i j

def Assignable (C : Circuit signature n 1) (i : Fin n) := Nonempty (Assigned C i)

lemma Assigned.unique (T : Assigned C i) (U : Assigned C j) (he : T.gate = U.gate) : i = j := by
  by_contra hne
  obtain ⟨ht,q,_,hq,hj⟩ := T.partner j (he.symm ▸ U.direct) hne
  obtain ⟨hu,_⟩ := U.partner i (he ▸ T.direct) (Ne.symm hne)
  have hj' : q ∈ joint C j i := by rwa [joint_comm]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hq (le_antisymm ((hu.2 h q hj').trans_eq he.symm) (ht.1 h q hj))
  exact hq (le_antisymm (ht.2 h q hj) (he.le.trans (hu.1 h q hj')))

private lemma after {w : Wire n C.size} (ha : w ∈ args C g)
    (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card) (hw : w = .input i) :
    ∃ r, Wire.gate g ∈ args C r := by
  obtain ⟨p,rfl,hp⟩ := slot_of_mem ha
  obtain ⟨s,hs⟩ := has_next hn hc hf he (hp.trans hw)
  exact ⟨s.1,hs ▸ slot_in (C := C) s⟩

private lemma build_assigned (hi : Wire.input i ∈ args C g)
    (hq : Wire.input i ∈ args C q) (hr : Wire.gate g ∈ args C r)
    (hgq : g ≠ q) (hqr : q ≠ r)
    (ha : ∀ j, Wire.input j ∈ args C g → i ≠ j → Extreme C i j g ∧ q ∈ joint C i j) :
    Assignable C i := by
  obtain ⟨p,rfl,hp⟩ := slot_of_mem hi
  obtain ⟨s,rfl,hs⟩ := slot_of_mem hq
  obtain ⟨t,rfl,ht⟩ := slot_of_mem hr
  have hgr := (C.program.lt_of_lines_wires_eq_gate t.1 t.2 _ ht).ne
  obtain ⟨b,hb⟩ := forced hp
  refine ⟨⟨p.1,b,{p.1,s.1,t.1},⟨?_,?_⟩,by simp,hi,?_,?_⟩⟩
  · rw [card_insert_of_notMem (by simp [hgq,hgr]),card_pair hqr]
  · intro a hh
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact directly hp b
    · exact directly hs b
    · exact hb _ ht
  · intro a hh
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inl hi
    · exact Or.inl hq
    · exact Or.inr hr
  · intro j hj hne
    exact ⟨(ha j hj hne).1,s.1,by simp,hgq.symm,(ha j hj hne).2⟩

lemma assign_private (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card) (hr : Ready C i)
    (hp : ∃ g, PrivateRead C i g) : Assignable C i := by
  classical
  let P := univ.filter (PrivateRead C i)
  have hp' : P.Nonempty := by
    obtain ⟨a,ha⟩ := hp
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  let g := P.max' hp'
  have hg : PrivateRead C i g := (mem_filter.mp (max'_mem P hp')).2
  by_cases hq : ∃ q, Wire.input i ∈ args C q ∧ q ≠ g
  · obtain ⟨q,ha,hne⟩ := hq
    obtain ⟨r,hgs⟩ := after hg.1 hn hc hf he rfl
    have hqr : q ≠ r := by
      rintro rfl
      have hx : q ∈ P := mem_filter.mpr ⟨mem_univ _,private_of_gate ha hgs⟩
      obtain ⟨p,hp',hwire⟩ := slot_of_mem hgs
      have hlt := C.program.lt_of_lines_wires_eq_gate p.1 p.2 _ hwire
      rw [hp'] at hlt
      exact hlt.not_ge (le_max' P q hx)
    exact build_assigned hg.1 ha hgs hne.symm hqr (fun j hj h => (h (hg.2 j hj)).elim)
  obtain ⟨T⟩ := hr
  have heq : T.gate = g := by_contra fun h => hq ⟨T.gate,T.direct,h⟩
  exact ⟨⟨T.gate,T.bit,T.set,T.triple,T.main,T.direct,
    fun a h => (T.role a h).imp And.right And.right,
    fun j hj h => (h (hg.2 j (heq ▸ hj))).elim⟩⟩

lemma assign_paired (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card) (hne : i ≠ j)
    (hp : 1 < (joint C i j).card) : Assignable C i := by
  let R := joint C i j
  have hR : R.Nonempty := card_pos.mp (lt_trans Nat.zero_lt_one hp)
  have hx : ∃ g ∈ R, Extreme C i j g := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨R.min' hR,min'_mem _ _,fun _ => min'_le R,fun h' => (h.asymm h').elim⟩
    exact ⟨R.max' hR,max'_mem _ _,fun h' => (h.asymm h').elim,fun _ => le_max' R⟩
  obtain ⟨g,hg,hext⟩ := hx
  obtain ⟨q,hq,hqg⟩ := exists_mem_ne hp g
  obtain ⟨hi,hj⟩ := mem_joint.mp hg
  obtain ⟨hqi,hqj⟩ := mem_joint.mp hq
  obtain ⟨r,hr⟩ := after hi hn hc hf he rfl
  have hqr : q ≠ r := by
    rintro rfl
    exact hne ((private_of_gate hqi hr).2 j hqj)
  apply build_assigned hi hqi hr hqg.symm hqr
  intro l hl hil
  have hel : l = j := Wire.input.inj (arg_unique hi hl hj
    (fun h => hil (Wire.input.inj h).symm) (fun h => hne (Wire.input.inj h).symm))
  subst l
  exact ⟨hext,hq⟩

theorem assignable (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E k) (he : 1 < E.card) (hk : 1 ≤ k) (hi : i ∈ E)
    (hr : Ready C i) (hl : (readers C (.input i)).card ≤ k) : Assignable C i := by
  rcases private_or_repeated hc hf he hk hi hl with h | ⟨j,hne,h⟩
  · exact assign_private hn hc (hf.mono hk) he hr h
  · exact assign_paired hn hc (hf.mono hk) he hne h

end QGCT.Quantum.Triples
