module

public import QGCT.Cycles.SatCloudJoin

/-!
# Semantic compression of closed clauses with short addresses

After removing duplicate literals, only clauses touching a long name
need their actual syntax. The short-only clauses are represented by one
truth table of fixed size for each fixed address threshold.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Summary
variable {w u v z : Word} {A B : CNF ℕ} {C D : Clause ℕ} {τ : ℕ → Bool}

def short (a : ℕ) (A : CNF ℕ) := A.filter (fun C => decide (¬far a C))

def fill (a : ℕ) (z : BitString (2^a)) (v : ℕ) := if hv : v < 2^a then z ⟨v,hv⟩ else false

def table (a : ℕ) (A : CNF ℕ) (z : BitString (2^a)) := CNF.eval (fill a z) (short a A)

def wide (a : ℕ) (A : CNF ℕ) := (touching a A).map List.dedup

def records (a : ℕ) (X : Content) := X.pending.dedup :: wide a X.closed

theorem table_read (a : ℕ) (A : CNF ℕ) (τ : ℕ → Bool) :
    table a A (fun i => τ i.val) = CNF.eval τ (short a A) := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  obtain ⟨C,hC,h⟩ := List.mem_flatten.mp hl
  have he : ¬far a C := of_decide_eq_true (List.mem_filter.mp hC).2
  have hh : l.1 < 2^a := lt_of_not_ge (fun ha => he ⟨l,h,ha⟩)
  exact dite_eq_left hh

theorem dedup_eval (τ : ℕ → Bool) (C : Clause ℕ) :
    Clause.eval τ C.dedup = Clause.eval τ C := by
  rw [Bool.eq_iff_iff,Clause.eval,Clause.eval,List.any_eq_true,List.any_eq_true]
  simp only [List.mem_dedup]

theorem wide_eval (a : ℕ) (A : CNF ℕ) (τ : ℕ → Bool) :
    CNF.eval τ (wide a A) = CNF.eval τ (touching a A) := by
  simp only [wide,CNF.eval,List.all_map,Function.comp_def,dedup_eval]

theorem read (a : ℕ) (A : CNF ℕ) (τ : ℕ → Bool) :
    CNF.eval τ A = (CNF.eval τ (wide a A) && table a A (fun i => τ i.val)) := by
  rw [table_read,wide_eval,Bool.eq_iff_iff,Bool.and_eq_true]
  constructor
  · intro h
    have hh := List.all_eq_true.mp h
    exact ⟨List.all_eq_true.mpr (fun C hC => hh C (List.mem_filter.mp hC).1),
      List.all_eq_true.mpr (fun C hC => hh C (List.mem_filter.mp hC).1)⟩
  rintro ⟨hi,hj⟩
  refine List.all_eq_true.mpr fun C hC => ?_
  by_cases hh : far a C
  · exact List.all_eq_true.mp hi _ (List.mem_filter.mpr ⟨hC,decide_eq_true hh⟩)
  exact List.all_eq_true.mp hj _ (List.mem_filter.mpr ⟨hC,decide_eq_true hh⟩)

structure Same (X Y : Content) : Prop where
  closed : ∀ τ, CNF.eval τ X.closed = CNF.eval τ Y.closed
  pending : ∀ τ, Clause.eval τ X.pending = Clause.eval τ Y.pending
  digits : X.digits = Y.digits

variable {X X' Y Y' : Content}

theorem Same.refl (X : Content) : Same X X := ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem same_of_records (hv : X.digits = Y.digits) (he : records a X = records a Y)
    (ht : table a X.closed = table a Y.closed) : Same X Y := by
  obtain ⟨hc,hh⟩ := List.cons.inj he
  refine ⟨fun τ => ?_,fun τ => ?_,hv⟩
  · rw [read a,read a Y.closed,hh,ht]
  rw [← dedup_eval τ X.pending,← dedup_eval τ Y.pending,hc]

theorem singleton_eval (τ : ℕ → Bool) (b : Bool) (C : Clause ℕ) :
    CNF.eval τ (single b C) = ((!b) || Clause.eval τ C) := by
  cases b <;> simp [single,CNF.eval]

theorem Same.joined (hX : Same X X') (hY : Same Y Y') (F : Flags) (τ : ℕ → Bool) :
    CNF.eval τ (join X Y F) = CNF.eval τ (join X' Y' F) := by
  have h (C D : Clause ℕ) : Clause.eval τ (C ++ D) = (Clause.eval τ C || Clause.eval τ D) :=
    List.any_append
  simp only [join,CNF.eval_append,singleton_eval,h,hX.closed,hX.pending,hX.digits,
    hY.closed,hY.pending,hY.digits]


end Summary

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
