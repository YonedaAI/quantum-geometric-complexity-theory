module

public import QGCT.Quantum.ChainBound

/-!
# Variables that can eliminate three nearby gates

If two distinct gates read the same variable, force the later one.
It has a consumer strictly later than both. If the sole gate reading
a variable has two consumers, force that gate instead. These savings
survive simultaneous restrictions of other variables.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components QGCT.Quantum.Elimination

namespace QGCT.Quantum.Triples

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  {i : Fin n} {p q : C.Slot}

def sources (C : Circuit signature n 1) : Wire n C.size → Finset (Fin n)
  | .input i => {i}
  | .gate g => univ.filter fun j => Wire.input j ∈ args C g

def nearby (C : Circuit signature n 1) (g : Fin C.size) : Finset (Fin n) :=
  (args C g).biUnion (sources C)

lemma sources_card (C : Circuit signature n 1) (w : Wire n C.size) : (sources C w).card ≤ 2 := by
  cases w with
  | input i => simp [sources]
  | gate g =>
    apply le_trans _ (card_args C g)
    exact card_le_card_of_injOn Wire.input (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Wire.input.inj h)

lemma nearby_card (C : Circuit signature n 1) (g : Fin C.size) : (nearby C g).card ≤ 4 := by
  have h := sum_le_card_nsmul (args C g) (fun w => (sources C w).card) 2
    (fun w _ => sources_card _ _)
  rw [smul_eq_mul] at h
  exact card_biUnion_le.trans (h.trans (Nat.mul_le_mul_right 2 (card_args _ _)))

def Removable (C : Circuit signature n 1) (i : Fin n) (b : Bool) (g : Fin C.size) : Prop :=
  i ∈ nearby C g ∧ ∀ α : BitString n → BitString n, (∀ x, α x i = b) → freeOn C α g

def Triple (C : Circuit signature n 1) (i : Fin n) (b : Bool) (T : Finset (Fin C.size)) : Prop :=
  T.card = 3 ∧ ∀ g ∈ T, Removable C i b g

def Rich (C : Circuit signature n 1) (i : Fin n) : Prop := ∃ b T, Triple C i b T

lemma directly (hp : C.slotWire p = .input i) (b : Bool) : Removable C i b p.1 := by
  constructor
  · exact mem_biUnion.mpr ⟨.input i,hp ▸ slot_in p,mem_singleton_self _⟩
  intro α h
  refine ⟨p.2,b,fun x => ?_⟩
  change valueOn C α (C.slotWire p) x = b
  rw [hp]
  exact h x

lemma forced (hp : C.slotWire p = .input i) :
    ∃ b, ∀ q : C.Slot, C.slotWire q = .gate p.1 → Removable C i b q.1 := by
  obtain ⟨b,c,h⟩ := force_gate (C.program.lines p.1).op p.2
  refine ⟨b, fun q hq => ⟨?_,?_⟩⟩
  · refine mem_biUnion.mpr ⟨.gate p.1,hq ▸ slot_in q,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,hp ▸ slot_in p⟩
  intro α ha
  refine ⟨q.2,c,fun x => ?_⟩
  change valueOn C α (C.slotWire q) x = c
  rw [hq,valueOn_gate]
  apply h
  change valueOn C α (C.slotWire p) x = b
  rw [hp]
  exact ha x

lemma has_next (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card)
    (hp : C.slotWire p = .input i) : ∃ q : C.Slot, C.slotWire q = .gate p.1 := by
  apply reader
  intro h
  obtain ⟨o,ho⟩ := C.mem_outputsFinset.mp (hn _ h)
  rw [Subsingleton.elim o 0] at ho
  obtain ⟨b,c,hc'⟩ := force_gate (C.program.lines p.1).op p.2
  obtain ⟨j,hj,hji⟩ := exists_mem_ne he i
  obtain ⟨x,y,hx,hy,_,hne⟩ := hf.fixed hj hji b
  have hval (z : BitString n) (hz : z i = b) : f z = c := by
    have heq : f z = C.program.trace interpretation z (C.outputs 0) := (congrFun (hc z) 0).symm
    rw [heq, ho, C.program.trace_gate]
    apply hc'
    change C.program.trace interpretation z (C.slotWire p) = b
    rw [hp]
    exact hz
  exact hne ((hval _ hx).trans (hval _ hy).symm)

lemma rich_of_three {a b c : Fin C.size} {z : Bool}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Removable C i z a) (hb : Removable C i z b) (hc : Removable C i z c) : Rich C i := by
  refine ⟨z,{a,b,c},?_,?_⟩
  · rw [card_insert_of_notMem (by simp [hab,hac]), card_pair hbc]
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> assumption

lemma two_gates (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card)
    (hp : C.slotWire p = .input i) (hq : C.slotWire q = .input i) (hlt : p.1 < q.1) :
    Rich C i := by
  obtain ⟨r,hr⟩ := has_next hn hc hf he hq
  obtain ⟨b,hb⟩ := forced hq
  have hqr := C.program.lt_of_lines_wires_eq_gate r.1 r.2 _ hr
  exact rich_of_three hlt.ne (hlt.trans hqr).ne hqr.ne
    (directly hp b) (directly hq b) (hb r hr)

lemma chains (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card)
    (hs : ∀ i ∈ E, ¬Rich C i) : Nonempty (Chains C E) := by
  have hu : ∀ i ∈ E, ∀ p q : C.Slot,
      C.slotWire p = .input i → C.slotWire q = .input i → p.1 = q.1 := by
    intro i hi p q hp hq
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact (hs _ hi (two_gates hn hc hf he hp hq h)).elim
    · exact h
    · exact (hs _ hi (two_gates hn hc hf he hq hp h)).elim
  obtain ⟨R⟩ := readers_exist hc hf he hu
  choose later h₁ using fun i : ↥E => has_next hn hc hf he (R.source i)
  refine ⟨⟨R,later,h₁,?_⟩⟩
  intro i p hp
  by_contra hne
  obtain ⟨b,hb⟩ := forced (R.source i)
  have hlt := C.program.lt_of_lines_wires_eq_gate p.1 p.2 _ hp
  have hlt' := C.program.lt_of_lines_wires_eq_gate (later i).1 (later i).2 _ (h₁ i)
  exact hs i i.property (rich_of_three hlt.ne hlt'.ne hne
    (directly (R.source i) b) (hb p hp) (hb _ (h₁ i)))

end QGCT.Quantum.Triples
