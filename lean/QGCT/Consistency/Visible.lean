module

public import QGCT.Consistency.Indexed
public import QGCT.Catalog.Cost

/-!
# Price of testing an arbitrary finite set of visible labels

Repeated program outputs do not increase the width available
to distinguish labels. A label test needs only the distinct
visible wires, of which there are at most n plus the gate count.
This bound remains valid without any restriction on k.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Signals

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Fragment QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

variable {G : Word → BitString k} {tag : BitString r} {t : ℕ}


open Observer

variable {L : BitString n → BitString k}

theorem fields_le (L : BitString n → BitString k) :
    poolCost (↑(fields L) : Pool n) ≤ complexity interpretation L ∧
    (fields L).card ≤ min k (n+complexity interpretation L) := by
  obtain ⟨c,hc,hm⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := L)
  have ht : (↑(fields L) : Pool n) ⊆ available interpretation c.program := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨c.outputs i,funext fun x => congrFun (hc x) i⟩
  rw [←hm]
  refine ⟨poolCost_le _ ht,le_min (Observer.width _) ?_⟩
  rw [←Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard ht).trans (Catalog.available_card_le _)

theorem test (L : BitString n → BitString k) (a : BitString k) :
    Synthesis interpretation ↑(fields L) {fun x => decide (L x = a)}
      (2*(fields L).card+1) := by
  by_cases h : ∃ y, L y = a
  swap
  · exact (Synthesis.of_forall_eq_const (s := ↑(fields L)) (f := fun x => decide (L x = a))
      false (fun x => decide_eq_false fun he => h ⟨x,he⟩)).mono .rfl .rfl (by omega)
  obtain ⟨y,rfl⟩ := h
  have ht := Synthesis.forall_mem (s := ↑(fields L)) (fields L)
    (fun v x => decide (v x = v y)) (fun _ => 1)
    (fun v hv => Synthesis.literal hv (v y))
  apply Synthesis.congr_iff (ht.mono .rfl .rfl (by simp [mul_comm]))
  intro x
  simp only [decide_eq_true_eq]
  refine ⟨fun hh => funext fun i => hh _ (mem_image_of_mem (fun i x => L x i) (mem_univ i)),?_⟩
  intro hh v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact congrFun hh i

theorem finite_test (L : BitString n → BitString k) (D : Finset (BitString k)) :
    Synthesis interpretation ↑(fields L) {fun x => decide (L x ∉ D)}
      (D.card*(2*(fields L).card+2)+2) := by
  have ht := Synthesis.exists_mem D (fun a x => decide (L x = a))
    (fun _ => 2*(fields L).card+1) (fun a _ => test L a)
  apply Synthesis.congr_iff (ht.not.mono .rfl .rfl (by simp))
  intro x
  simp

theorem table (L : BitString n → BitString k) (D : Finset (BitString k)) :
    complexity interpretation (single (fun x => decide (L x ∉ D))) ≤
      complexity interpretation L + D.card * (2*min k (n+complexity interpretation L)+2)+2 := by
  let h := fun x => decide (L x ∉ D)
  rw [←optimalPrice_singleton]
  have hm := (optimalPrice n).mono (show ({h} : Pool n) ⊆ {h} ∪ ↑(fields L) from
    Set.subset_union_left)
  have ht := hm.trans (Voting.synthesis_cost (finite_test L D))
  rw [add_assoc]
  exact ht.trans (Nat.add_le_add (fields_le L).1 (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (fields_le L).2) _)) _))

end QGCT.Consistency.Signals
