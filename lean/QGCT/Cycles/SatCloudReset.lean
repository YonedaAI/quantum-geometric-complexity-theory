module

public import QGCT.Cycles.SatCloudSuffixDepth

/-!
# A fixed parser synchronizer for every raw prefix

A short tautological clause returns the outer frame parser to its
start even if an arbitrary prefix stops halfway through a tagged pair.
It lets a common suffix impose constraints on the preceding clauses.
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

def Aligned (P : Word) :=
  ∀ x : Word, frames (P ++ x) = frames P ++ frames x

theorem aligned_delimit (y : Word) : Aligned (delimit y) := by
  intro x
  have he : frames (delimit y) = [y] := by
    simpa only [List.append_nil,frames_nil] using frames_delimit_append y []
  rw [frames_delimit_append,he]
  rfl

theorem Aligned.append {P Q : Word} (h : Aligned P) (hh : Aligned Q) :
    Aligned (P ++ Q) := by
  intro x
  rw [List.append_assoc,h,hh,h,List.append_assoc]

theorem Aligned.first {P : Word} (h : Aligned P) : Aligned (false::P) := by
  intro x
  simp [frame_head,h x]

theorem Aligned.pair {P : Word} (h : Aligned P) (hp : P ≠ []) (b : Bool) :
    Aligned (true::b::P) := by
  intro x
  have he := h x
  have hn : P ++ x ≠ [] := by simp [hp]
  rw [frames_of_ne_nil hn,frames_of_ne_nil hp,List.cons_append,List.cons.injEq] at he
  simp only [List.cons_append,frame_head,undelimit_true_cons_cons,
    dropDelimited_true_cons_cons,he.1,he.2]

def reset := delimit [false,true,false,true,true]

theorem reset_length : reset.length = 11 := rfl

theorem reset_align (P : Word) : Aligned (P ++ reset) := by
  match P with
  | [] => exact aligned_delimit _
  | [true] =>
    exact (aligned_delimit [true]).append (aligned_delimit [true,false,true,true])
  | false::P => exact (reset_align P).first
  | true::b::P =>
    exact (reset_align P).pair (by simp [reset]) b

theorem reset_decode (P x : Word) :
    formula (P ++ reset ++ x) = formula (P ++ reset) ++ formula x := by
  simp only [parse,reset_align P x,List.map_append]

theorem reset_good (τ : ℕ → Bool) : CNF.eval τ (formula reset) = true := by
  have hh : formula reset = [[(0,false),(0,true)]] := by
    have hf : frames reset = [[false,true,false,true,true]] := by
      simpa only [reset,List.append_nil,frames_nil] using
        frames_delimit_append [false,true,false,true,true] []
    rw [parse,hf,List.map_cons,List.map_nil,clause]
    simp only [frame_head,undelimit_false_cons,undelimit_true_cons_cons,undelimit_nil,
      dropDelimited_false_cons,dropDelimited_true_cons_cons,dropDelimited_nil,
      frames_nil,List.map_cons,List.map_nil]
    rfl
  rw [hh]
  cases he : τ 0 <;> simp [Clause.eval,Literal.eval,he]

theorem after_reset (x : Word) : reset ++ x ∈ sat.language ↔ x ∈ sat.language := by
  have he : formula (reset ++ x) = formula reset ++ formula x := reset_decode [] x
  rw [semantics,semantics,he]
  simp only [CNF.eval_append,reset_good,Bool.true_and]

def tailWord (k : ℕ) : Word :=
  [true,false,true,true,true,false,true,true,true,true,true,false] ++ List.replicate k true

theorem tail_length (k : ℕ) : (tailWord k).length = 12+k := by simp [tailWord];omega

theorem tail_eval (k : ℕ) (τ : ℕ → Bool) : CNF.eval τ (formula (tailWord k)) = true := by
  let v := undelimit (List.replicate k true)
  have hh : undelimit (tailWord k) = false :: (delimit [false,true] ++ v) := rfl
  have hd : dropDelimited (tailWord k) = [] := discard_true k
  have he : ∃ C : Clause ℕ, formula (tailWord k) = [(0,false)::(0,true)::C] := by
    rw [parse,frames_of_ne_nil (by simp [tailWord]),hh,hd,frames_nil,List.map_cons,
      List.map_nil,clause,frame_head,dropDelimited_false_cons,frames_delimit_append,
      List.map_cons,List.map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨C,hC⟩ := he
  rw [hC]
  cases ht : τ 0 <;> simp [Clause.eval,Literal.eval,ht]


end Suffix

end CloudGeometry

end QGCT.Cycles
