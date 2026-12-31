module

public import QGCT.Gap.TupleCrossingPaint

/-!
# Cost of each of the two vertex families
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

variable {U : Pool (arity g d)}


theorem strip_cost (hU : needed P s d ⊆ U) (i : Fin G) (w : Option (BitString d)) :
    Synthesis interpretation U {strip P s i w} 15 := by
  let z := fun b x => named P s b i x && matchPaint P s b w x
  have he : strip P s i w = fun x => z false x || z true x := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [strip,z,named,matchPaint,Bool.exists_bool]
  rw [he]
  exact ((Synthesis.of_mem (named_in hU false i)).and (paint_cost hU false w)).or
    ((Synthesis.of_mem (named_in hU true i)).and (paint_cost hU true w))

def axes (P : Plan g G) (s : Bool) (d : ℕ) : Pool (arity g d) :=
  (Set.range fun e : Fin G × BitString d => band P s e.1 e.2) ∪
  (Set.range fun e : Fin G × Option (BitString d) => strip P s e.1 e.2)

def bank (P : Plan g G) (s : Bool) (d : ℕ) : Pool (arity g d) :=
  Set.range fun e : Fin G × BitString d × Option (BitString d) => vertex P s e.1 e.2.1 e.2.2

theorem axes_cost (hU : needed P s d ⊆ U) :
    Synthesis interpretation U (axes P s d) (G*2^d*3 + G*(2^d+1)*15) := by
  have hl := Synthesis.family (fun e : Fin G × BitString d => band P s e.1 e.2)
    (fun _ => 3) (fun e => band_cost hU e.1 e.2)
  have hr := Synthesis.family (fun e : Fin G × Option (BitString d) => strip P s e.1 e.2)
    (fun _ => 15) (fun e => strip_cost hU e.1 e.2)
  simpa [axes,rows] using hl.union hr

theorem vertex_cost (hu : axes P s d ⊆ U) :
    Synthesis interpretation U (bank P s d) (G*(2^d*(2^d+1))) := by
  let f := fun e : Fin G × BitString d × Option (BitString d) => vertex P s e.1 e.2.1 e.2.2
  have hh (e) : Synthesis interpretation U {f e} 1 := by
    have hl : band P s e.1 e.2.1 ∈ U := hu (Or.inl ⟨(e.1,e.2.1),rfl⟩)
    have hr : strip P s e.1 e.2.2 ∈ U := hu (Or.inr ⟨(e.1,e.2.2),rfl⟩)
    exact (Synthesis.of_mem hl).and (Synthesis.of_mem hr)
  simpa [bank,f,rows] using Synthesis.family f (fun _ => 1) hh

def bankFee (g G d : ℕ) :=
  prep g G d + (G*2^d*3 + G*(2^d+1)*15 + G*(2^d*(2^d+1)))

theorem bank_cost (P : Plan g G) (s : Bool) (d : ℕ) :
    Synthesis interpretation (inputs _) (bank P s d) (bankFee g G d) :=
  (supply P s d).trans ((axes_cost Set.subset_union_right).trans
    (vertex_cost Set.subset_union_right))

theorem endpoint_in (P : Plan g G) (s : Bool) (v : BitString (arity g d)) (b : Bool) :
    endpoint P s v b ∈ bank P s d := ⟨(group P v b,row v b,paint P s v b),rfl⟩

end Crossing

end Cells

end QGCT.Gap.Tuple