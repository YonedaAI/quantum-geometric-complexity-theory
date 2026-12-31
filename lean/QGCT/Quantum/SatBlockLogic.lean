module

public import QGCT.Quantum.SatBlockAppend

/-!
# Compiling the three De Morgan operations without hidden consumers
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {U : Finset (Wire L m)} {W : List (Wire L m)}

lemma Ready.neg (h : Ready e η S (f :: R) g p) :
    Ready e η S ((fun x => !(f x)) :: R) (g+1) p := by
  obtain ⟨m,P,U,W,h⟩ := h
  have hx := h.stack
  cases W with
  | nil => simp at hx
  | cons w W =>
    rw [List.map_cons,List.cons.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    refine h.append (l:=⟨.not,![w]⟩) (T:=W) rfl (fun v => ?_) ?_
    · simp [incidence,List.count_cons,signature]
    funext x
    rw [value,fresh,Program.trace_gate_last]
    rfl

def combine (z : Bool) (f h : BooleanFunction n) : BooleanFunction n :=
  fun x => if z then f x && h x else f x || h x

def pair (z : Bool) (w u : Wire L m) : Line signature L m :=
  if z then ⟨.and,![w,u]⟩ else ⟨.or,![w,u]⟩

lemma pair_count (z : Bool) (w u v : Wire L m) (W : List (Wire L m)) :
    (u :: w :: W).count v = W.count v + incidence (pair z w u) v := by
  cases z <;>
    change _ = W.count v + ∑ i : Fin 2, if ![w,u] i = v then (1:ℕ) else 0
  all_goals rw [Fin.sum_univ_two]; simp [List.count_cons,add_assoc]; congr

lemma Ready.pair (z : Bool) (hR : Ready e η S (h :: f :: R) g p) :
    Ready e η S (combine z f h :: R) (g+1) p := by
  obtain ⟨m,P,U,W,hR⟩ := hR
  have hx := hR.stack
  match W with
  | [] => simp at hx
  | [_] => simp at hx
  | u :: w :: W =>
    simp only [List.map_cons,List.cons.injEq] at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    refine hR.append (l:=SatBlock.pair z w u) (T:=W) rfl (fun v => pair_count z w u v W) ?_
    funext x
    rw [value,fresh,Program.trace_gate_last]
    cases z <;> rfl


end QGCT.Quantum.SatBlock
