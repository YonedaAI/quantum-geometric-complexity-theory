module

public import QGCT.Quantum.GateTriples
public import QGCT.Quantum.SignalCost

/-!
# Oriented certificates for simultaneous elimination

A pivot directly reads the chosen input. The other two gates are
earlier direct readers or later consumers of the pivot. When the
pivot itself has another raw input, at least one of the saved gates
is earlier. This extra information reduces the packing loss.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components QGCT.Quantum.Elimination

namespace QGCT.Quantum.Triples

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  {i : Fin n} {p q : C.Slot}

structure Strike (C : Circuit signature n 1) (i : Fin n) where
  gate : Fin C.size
  bit : Bool
  set : Finset (Fin C.size)
  triple : Triple C i bit set
  main : gate ∈ set
  direct : Wire.input i ∈ args C gate
  role : ∀ g ∈ set, (g ≤ gate ∧ Wire.input i ∈ args C g) ∨
    (gate < g ∧ Wire.gate gate ∈ args C g)
  spare : (∀ j, Wire.input j ∈ args C gate → i = j) ∨ ∃ g ∈ set, g < gate

def Ready (C : Circuit signature n 1) (i : Fin n) : Prop := Nonempty (Strike C i)

lemma double_read (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card)
    (hp : C.slotWire p = .input i) (hq : C.slotWire q = .input i) (hlt : p.1 < q.1) :
    Ready C i := by
  obtain ⟨r,hr⟩ := has_next hn hc hf he hq
  obtain ⟨b,hb⟩ := forced hq
  have hqr := C.program.lt_of_lines_wires_eq_gate r.1 r.2 _ hr
  have hpq := hlt.ne
  have hpr := (hlt.trans hqr).ne
  have hq' : Wire.input i ∈ args C q.1 := hq ▸ slot_in q
  refine ⟨⟨q.1,b,{p.1,q.1,r.1},⟨?_,?_⟩,by simp,hq',?_,Or.inr ⟨p.1,by simp,hlt⟩⟩⟩
  · rw [card_insert_of_notMem (by simp [hpq,hpr]), card_pair hqr.ne]
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact directly hp b
    · exact directly hq b
    · exact hb _ hr
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl ⟨hlt.le,hp ▸ slot_in p⟩
    · exact Or.inl ⟨le_rfl,hq'⟩
    · exact Or.inr ⟨hqr,hr ▸ slot_in r⟩

def Sole (C : Circuit signature n 1) (i : Fin n) : Prop :=
  ∀ p q : C.Slot, C.slotWire p = .input i → C.slotWire q = .input i → p.1 = q.1

lemma sole_of_not_ready (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card) (hi : ¬Ready C i) : Sole C i := by
  intro p q hp hq
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact (hi (double_read hn hc hf he hp hq h)).elim
  · exact h
  · exact (hi (double_read hn hc hf he hq hp h)).elim

lemma multiple_of_not_sole (hi : ¬Sole C i) :
    2 ≤ (readers C (.input i)).card := by
  by_contra! h
  apply hi
  intro p q hp hq
  have hp' : p.1 ∈ readers C (.input i) := mem_filter.mpr ⟨mem_univ _,hp ▸ slot_in p⟩
  have hq' : q.1 ∈ readers C (.input i) := mem_filter.mpr ⟨mem_univ _,hq ▸ slot_in q⟩
  exact card_le_one.mp (show (readers C (.input i)).card ≤ 1 by omega) _ hp' _ hq'

lemma chains_of_not_ready (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card)
    (hs : ∀ i ∈ E, ¬Ready C i) : Nonempty (Chains C E) := by
  obtain ⟨R⟩ := readers_exist hc hf he (fun i hi => sole_of_not_ready hn hc hf he (hs i hi))
  choose later h₁ using fun i : ↥E => has_next hn hc hf he (R.source i)
  refine ⟨⟨R,later,h₁,?_⟩⟩
  intro i p hp
  by_contra hne
  obtain ⟨b,hb⟩ := forced (R.source i)
  have hlt : R.marker i < p.1 := C.program.lt_of_lines_wires_eq_gate p.1 p.2 _ hp
  have hlt' : R.marker i < (later i).1 :=
    C.program.lt_of_lines_wires_eq_gate (later i).1 (later i).2 _ (h₁ i)
  apply hs i i.property
  refine ⟨⟨R.marker i,b,{R.marker i,p.1,(later i).1},⟨?_,?_⟩,by simp,R.raw_arg i,?_,
    Or.inl (fun _ hj => R.no_other_input hc hf he i hj)⟩⟩
  · rw [card_insert_of_notMem (by simp [hlt.ne,hlt'.ne]),card_pair hne]
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact directly (R.source i) b
    · exact hb _ hp
    · exact hb _ (h₁ i)
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl ⟨le_rfl,R.raw_arg i⟩
    · exact Or.inr ⟨hlt,hp ▸ slot_in p⟩
    · exact Or.inr ⟨hlt',(h₁ i) ▸ slot_in (later i)⟩

end QGCT.Quantum.Triples
