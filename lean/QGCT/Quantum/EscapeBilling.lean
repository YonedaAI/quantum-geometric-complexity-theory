module

public import QGCT.Quantum.EscapeFee

/-!
# Charges for two omitted labels meeting an incoming wire

A scarce mark together with a second raw mark gives an admission worth eleven at most for the second one, since the scarce variable itself must have been read exactly twice. Two ordinary raw marks cannot both exceed eleven.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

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


lemma raw_eq {l : Fin (m*m)} (he : Tags A i (.input l)) : i = l := by
  rcases he with ⟨_,he⟩|he
  · exact he
  exact (Wire.input.inj he).symm

lemma refund_of_fee (hs : i ∉ scarce A) (h : 11 < fee A i) : i ∈ refund A := by
  by_contra e
  simp only [fee,ite_eq_right hs,ite_eq_right e] at h
  split_ifs at h <;> omega

include f hm hc

lemma after_scarce (a : Lone A i g) (hj : j ∈ omitted A) (ne : j ≠ i)
    (he : Tags A j w) (hp : w ∈ parents C (.gate g)) :
    fee A j ≤ 2+9*(if g ∈ crowded A then 1 else 0) := by
  have ns : j ∉ scarce A := fun h => ne
    (Lone.unique (Pivotal.lonely f hm hc h he a.entry.1 hp) hm hc f a)
  cases w with
  | input l =>
    obtain rfl := raw_eq he
    have h := Pivotal.mem_crowded.mpr ⟨i,j,a,hj,ne.symm,hp⟩
    obtain ⟨r,nr,er⟩ := a.another hm hc f.toFrame ne.symm hp
    rw [ite_eq_left h]
    exact fee_shared ns (low (a.arm er nr f.toFrame)) ne.symm hp a.entry.2
  | gate d =>
    rcases he with ⟨_,he⟩|he
    · rw [Marks] at he
      rw [fee,ite_eq_left (Pivotal.multiple f hm hc a hj he.1 he.2 hp)]
      omega
    contradiction

lemma fee_raw (hi : i ∈ omitted A) (he : Tags A i w) (hh : w ∈ parents C (.gate g))
    (hw : 11 < fee A i) : Reads C i g := by
  cases w with
  | input l =>
    obtain rfl := raw_eq he
    exact hh
  | gate d => exact False.elim (Nat.not_lt_of_ge (fee_gate f hm hc hi he) (by omega))

lemma after_refund (hl : Low C i) (eg : Reads C i g) (hj : j ∈ omitted A)
    (ne : j ≠ i) (hs : j ∉ scarce A) (he : Tags A j w) (hp : w ∈ parents C (.gate g)) :
    fee A j ≤ 11 := by
  cases w with
  | input l =>
    obtain rfl := raw_eq he
    exact fee_shared hs hl ne.symm hp eg
  | gate d => exact (fee_gate f hm hc hj he).trans (by decide)

end QGCT.Quantum.Escape
