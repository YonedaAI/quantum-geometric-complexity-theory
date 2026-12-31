module

public import QGCT.Gap.TupleCrossingRead

/-!
# Cheap shared data for bank construction

All predicates of the group tag can be read from its
minterm library. The one additional comparison of the two
local columns is formed from the existing coordinate tests.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


def named (P : Plan g G) (s b : Bool) (i : Fin G) (x : BitString (arity g d)) :=
  decide (basis P s b i x)

def sharedFlag (P : Plan g G) (x : BitString (arity g d)) :=
  decide (mode P x = none)

def equal (g d : ℕ) (x : BitString (arity g d)) :=
  decide (col x false = col x true)

def names (P : Plan g G) (s : Bool) (d : ℕ) : Pool (arity g d) :=
  Set.range fun p : Bool × Fin G => named P s p.1 p.2

def needed (P : Plan g G) (s : Bool) (d : ℕ) : Pool (arity g d) :=
  Edges.pieces g d ∪ ((names P s d ∪ {sharedFlag P}) ∪ {equal g d})

theorem predicate (p : BitString g → Prop) {U : Pool (arity g d)} (hu : Edges.tags g d ⊆ U) :
    Synthesis interpretation U {fun x => decide (p (tag x))} (2^g+1) := by
  let I := univ.filter p
  let f := fun w : BitString g => fun x : BitString (arity g d) => decide (tag x = w)
  have hh := Synthesis.exists_mem I f (fun _ => 0)
    (fun w _ => Synthesis.of_mem (hu ⟨w,rfl⟩))
  have he : (fun x => decide (∃ w ∈ I, f w x = true)) =
      (fun x => decide (p (tag x))) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [I,f]
  rw [he] at hh
  have hc := card_le_univ I
  rw [rows] at hc
  exact hh.mono Set.Subset.rfl Set.Subset.rfl (by simp; omega)

theorem names_cost (P : Plan g G) (s : Bool) {U : Pool (arity g d)} (hu : Edges.tags g d ⊆ U) :
    Synthesis interpretation U (names P s d) (2*G*(2^g+1)) := by
  let f := fun e : Bool × Fin G => (named (d:=d) P s e.1 e.2)
  have hh (e) : Synthesis interpretation U {f e} (2^g+1) :=
    predicate (fun w => active (P w).1 s e.1 ∧
      (if e.1 then (P w).2.val.2 else (P w).2.val.1) = e.2) hu
  simpa [names,f] using Synthesis.family f (fun _ => 2^g+1) hh

theorem digit_in {U : Pool (arity g d)} (hp : Edges.pieces g d ⊆ U) (b c : Bool) (a : BitString d) :
    Edges.digit g b c a ∈ U := hp (Set.mem_iUnion.mpr ⟨(b,c),a,rfl⟩)

theorem equal_cost {U : Pool (arity g d)} (hp : Edges.pieces g d ⊆ U) :
    Synthesis interpretation U {equal g d} (2*2^d+1) := by
  let f := fun w : BitString d => fun x =>
    Edges.digit g false true w x && Edges.digit g true true w x
  have hh := Synthesis.exists_mem univ f (fun _ => 1) (fun w _ =>
    (Synthesis.of_mem (digit_in hp false true w)).and (Synthesis.of_mem (digit_in hp true true w)))
  apply hh.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) (by simp [mul_comm])
  apply Set.mem_singleton_iff.mpr
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [equal,decide_eq_true_eq,decide_eq_true_eq]
  simp only [f,Edges.digit,col,decide_eq_true_eq,Bool.and_eq_true,mem_univ,true_and]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h₁,h₂⟩ => h₁.trans h₂.symm⟩

end Crossing

end Cells

end QGCT.Gap.Tuple