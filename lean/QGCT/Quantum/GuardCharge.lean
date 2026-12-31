module

public import QGCT.Quantum.GuardRounds

/-!
# Charging local assignments to original slots

Each old argument slot is charged to the current source that can
explain a change at its original operand. For a gate no longer live
that source is the predecessor of its signed literal. The total
number of charges never exceeds twice the original gate count.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

def source : Wire n C.size → Wire n C.size
  | .input i => .input i
  | .gate g =>
    if g ∈ D.live then .gate g else
      match D.form g with
      | .pass (.lit p _) => p
      | _ => .gate g

def bills (w : Wire n C.size) :=
  univ.filter fun p : C.Slot => D.source (C.slotWire p) = w

def expense (w : Wire n C.size) := (D.bills w).card

def shield (w : Wire n C.size) := (D.bills w).biUnion fun p => D.context p.1

lemma shield_card (hb : D.Bound P) (w : Wire n C.size) :
    (D.shield w).card ≤ D.expense w * P :=
  Scope.Masking.Anchors.union_cost fun _ _ => hb _

lemma shield_sub (p : C.Slot) :
    D.context p.1 ⊆ D.shield (D.source (C.slotWire p)) :=
  fun _ h => mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,rfl⟩,h⟩

lemma shield_free (w : Wire n C.size) : Disjoint (D.shield w) D.active := by
  apply disjoint_left.mpr
  intro i hi ha
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hi
  exact disjoint_left.mp (D.free _ ) hp ha

lemma expense_sum :
    (∑ i, D.expense (.input i)) + (∑ g, D.expense (.gate g)) ≤ 2*C.size := by
  have h : (∑ w, D.expense w) = Fintype.card C.Slot := by
    have he := sum_fiberwise univ (fun p : C.Slot => D.source (C.slotWire p))
      (fun _ => 1 : C.Slot → ℕ)
    simpa [expense,bills] using he
  rw [← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type] at h
  exact h.trans_le (total_slots C)

lemma readers_sum :
    (∑ g, (D.readers (.gate g)).card) ≤ 2*C.size := by
  have h : (∑ g, (D.readers (.gate g)).card) =
      ∑ g ∈ D.live, (D.parents g).card := by
    simp only [readers,parents,card_filter]
    rw [sum_comm]
  rw [h]
  have h' := sum_le_sum (s:=D.live) (fun g _ => D.parents_card g)
  rw [sum_const,smul_eq_mul,mul_comm] at h'
  exact h'.trans (Nat.mul_le_mul_left _ D.live_le)

def weight (g : Fin C.size) := D.expense (.gate g) + (D.readers (.gate g)).card

def heavy (k : ℕ) := D.live.filter fun g => k < D.weight g

def costly (k : ℕ) := D.active.filter fun i => k < D.expense (.input i)

lemma cost_bound (k : ℕ) :
    k*((D.heavy k).card+(D.costly k).card) ≤ 4*C.size := by
  have h₁ : k*(D.heavy k).card ≤ ∑ g, D.weight g := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun _ hg => (mem_filter.mp hg).2.le).trans
      (sum_le_sum_of_subset (subset_univ _))
  have h₂ : k*(D.costly k).card ≤ ∑ i, D.expense (.input i) := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun _ hi => (mem_filter.mp hi).2.le).trans
      (sum_le_sum_of_subset (subset_univ _))
  simp only [weight,sum_add_distrib] at h₁
  rw [Nat.mul_add]
  have := D.readers_sum
  have := D.expense_sum
  omega

end QGCT.Quantum.Guard.Chart
