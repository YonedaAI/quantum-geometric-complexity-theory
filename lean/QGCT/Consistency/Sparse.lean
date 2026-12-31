module

public import QGCT.Consistency.MixedLabels

/-!
# Full-input transfer with a sparse class on either side

The cost of recovering a full table is controlled by the smaller
of the negative and pure positive label counts, and the number
of distinct visible wires. No bound on the formal width k is needed.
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

def minority (G : Word → BitString k) (n : ℕ) :=
  min (negative G n).card (positive G n).card

def entries (G : Word → BitString k) (n : ℕ) :=
  min (negative G n).card (clear G n).card

def bill (G : Word → BitString k) (n : ℕ) :=
  cost G n + entries G n * (2*min k (n+cost G n)+2) + 4

theorem positive_table (L : BitString n → BitString k) (D : Finset (BitString k)) :
    complexity interpretation (single (fun x => decide (L x ∈ D))) ≤
      complexity interpretation L + D.card * (2*min k (n+complexity interpretation L)+2)+1 := by
  let h := fun x => decide (L x ∈ D)
  have he : Synthesis interpretation ↑(fields L) {h} (D.card*(2*(fields L).card+2)+1) := by
    have ht := Synthesis.exists_mem D (fun a x => decide (L x = a))
      (fun _ => 2*(fields L).card+1) (fun a _ => test L a)
    apply Synthesis.congr_iff (ht.mono .rfl .rfl (by simp))
    intro x
    simp [h]
  rw [←optimalPrice_singleton]
  have hm := (optimalPrice n).mono (show ({h} : Pool n) ⊆ {h} ∪ ↑(fields L) from
    Set.subset_union_left)
  have ht := hm.trans (Voting.synthesis_cost he)
  rw [add_assoc]
  exact ht.trans (Nat.add_le_add (fields_le L).1 (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (fields_le L).2) _)) _))

theorem avoid_cost (G : Word → BitString k) (n : ℕ) : decodePrice G n + 2 ≤ bill G n := by
  rw [decodePrice,Centered.excess_eq,slice_eq,bill,entries]
  rcases le_total (negative G n).card (clear G n).card with hl|hl
  · rw [min_eq_left hl]
    have hh := Nat.add_le_add_right
      (table (fun x : BitString n => G (List.ofFn x)) (negative G n)) 2
    have he : Fragment.slice (avoid G n) n =
        fun x : BitString n => decide (G (List.ofFn x) ∉ negative G n) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [Fragment.slice,avoid]
    rw [he]
    exact hh
  rw [min_eq_right hl]
  have hh := Nat.add_le_add_right
    (positive_table (fun x : BitString n => G (List.ofFn x)) (clear G n)) 2
  have he : Fragment.slice (avoid G n) n =
      fun x : BitString n => decide (G (List.ofFn x) ∈ clear G n) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Fragment.slice,avoid,decide_eq_true_eq]
    exact (mem_clear List.length_ofFn).symm
  rw [he]
  exact hh.trans (Nat.le_succ _)

theorem entries_le (G : Word → BitString k) (n : ℕ) : entries G n ≤ minority G n :=
  min_le_min_left _ (card_le_card (clear_subset G n))

theorem estimate (G : Word → BitString k) (n : ℕ) :
    bill G n ≤ cost G n + minority G n*(2*(n+cost G n)+2)+4 :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul (entries_le _ _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _)) _) _

theorem Supports.gate_transfer {q' : BitString k → ℕ}
    (h : Supports G (Master.length m r) q') (hr : r ≤ 2^m)
    (ht : energy G (Master.length m r) q' < 2^r) :
    Centered.excess Prefix.sat.language m ≤ bill G (Master.length m r) :=
  (h.recover_all hr ht).trans (avoid_cost _ _)

theorem dichotomy (h : Supports G (Master.length m r) (fun _ => t)) (hr : r ≤ 2^m) :
    Centered.excess Prefix.sat.language m ≤ bill G (Master.length m r) ∨
      2^r ≤ (liable G (Master.length m r)).card*(36*t^2) := by
  apply or_iff_not_imp_right.mpr
  intro he
  exact h.gate_transfer hr (by rw [energy_const]; exact lt_of_not_ge he)

end QGCT.Consistency.Signals
