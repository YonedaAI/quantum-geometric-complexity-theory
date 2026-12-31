module

public import QGCT.Consistency.Threads

/-!
# Residual cost with several outputs

An observed wire may lack readers. It pays for at most two
incidences, even when it is itself a primary input. Every
unobserved exit still needs two readers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning.Observer

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}

variable {O : Finset (Bit n)} {T : Finset (Node n)}


def Terminal (D : Finset (Node n)) (O : Finset (Bit n)) (v : Bit n) :=
  v ∈ O ∨ 2 ≤ (reads D v).card

structure Exits (f : Bit n) (A : Finset (Fin n)) (D : Finset (Node n))
    (O : Finset (Bit n)) (E : Finset (Bit n)) : Prop where
  inside : E ⊆ wires A D
  card : E.card = A.card
  terminal : ∀ v ∈ E, Terminal D O v
  signed : ∀ v ∈ E, ∃ i ∈ A, Signed f i v

theorem exits (hf : Produces D O) (hs : Sees O f) (hp : Pairs f A) (hn : 2 ≤ A.card) :
    ∃ E, Exits f A D O E := by
  have he : ∀ i ∈ A, ∃ v ∈ wires A D, Signed f i v ∧ Terminal D O v :=
    fun _ hi => endpoint hf hs hi (hp.alive hn hi)
  choose! v hv ha hb using he
  refine ⟨A.image v,image_subset_iff.mpr hv,?_,?_,?_⟩
  · apply card_image_of_injOn
    intro i hi j hj he
    exact of_not_not fun hn => (hp i hi j hj hn).distinct (ha i hi) (ha j hj) he
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact hb i hi
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  exact ⟨i,hi,ha i hi⟩

theorem residual (hf : Produces D O) (hs : Sees O f) (hp : Pairs f A) (ho : O.Nonempty) :
    2*A.card ≤ D.card + 2*O.card := by
  by_cases hn : 2 ≤ A.card
  swap
  · have := card_pos.mpr ho
    omega
  obtain ⟨T,ht,h⟩ := hf.core
  obtain ⟨E,hE⟩ := exits h.live hs hp hn
  let W := wires A T
  have hu (w) (hw : w ∈ W) :
      1 + (if w ∈ E then 1 else 0) ≤ (reads T w).card + (if w ∈ O then 2 else 0) := by
    by_cases h₁ : w ∈ O
    · rw [ite_eq_left h₁]
      split <;> omega
    rw [ite_eq_right h₁]
    by_cases h₂ : w ∈ E
    · rw [ite_eq_left h₂]
      exact (hE.terminal w h₂).resolve_left h₁
    rw [ite_eq_right h₂]
    exact (baseline h hs hp hn w hw).resolve_left h₁
  have hz := sum_le_sum hu
  have he : E ⊆ W := hE.inside
  simp only [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr he,sum_const,smul_eq_mul,
    mul_one,hE.card] at hz
  have hw : W.card = A.card + T.card := h.wire_count A
  have hq := total W T
  have hm := card_le_card (show W ∩ O ⊆ O from inter_subset_right)
  have := card_le_card ht
  omega

theorem Sees.nonempty (hs : Sees O f) (hp : Pairs f A) (hn : 2 ≤ A.card) :
    O.Nonempty := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨x,y,_,he⟩ := hp.alive hn hi
  obtain ⟨v,hv,_⟩ := hs.changes he
  exact ⟨v,hv⟩

end QGCT.Consistency.Pruning.Observer
