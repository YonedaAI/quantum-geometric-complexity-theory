module

public import QGCT.Consistency.Short

/-!
# A sign bit at arbitrary distance from another

The first sign closes a unit clause on variable zero. Extra
ones after it add two bits at a time without changing the decoded
sign. A unit on name one provides the other parity of lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


def head : Word := [true,true,true,false,true,true,true]

def tail (k : ℕ) : Word := delimit (List.replicate k true)

theorem head_length : head.length = 7 := rfl

theorem tail_length (k : ℕ) : (tail k).length = 2*k+1 := by
  rw [tail,length_delimit,List.length_replicate]

theorem drop (k : ℕ) : dropDelimited (List.replicate k true) = [] := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n+2 => rw [List.replicate_succ,List.replicate_succ,dropDelimited_true_cons_cons,ih _ (by omega)]

theorem first_bit (k : ℕ) (a : Bool) :
    Plain (head ++ a :: tail k) (fun τ => τ 0 = a) := by
  let s : Word := true :: false :: true :: a :: List.replicate k true
  have he : head ++ a :: tail k = delimit s := by
    simp [s,head,tail,delimit]
  have hh : clause s = [(0,a)] := by
    unfold s
    rw [clause,First.frames_cons,dropDelimited_true_cons_cons,
      dropDelimited_true_cons_cons,drop,frames_nil,List.map_cons,List.map_nil]
    rfl
  rw [he]
  refine ⟨_,Closed.single s,fun τ => ?_⟩
  simp [hh,Clause.eval,Literal.eval]

theorem bridge :
    ∃ x : Word, x.length = 9 ∧ Plain x (fun τ => τ 1 = false) := by
  let s : Word := [true,true,true,true]
  have hh : clause s = [(1,false)] := by
    unfold s
    rw [clause,First.frames_cons,dropDelimited_true_cons_cons,
      dropDelimited_true_cons_cons,dropDelimited_nil,frames_nil,List.map_cons,List.map_nil]
    rfl
  exact ⟨delimit s,rfl,_,Closed.single s,fun τ => by simp [hh,Clause.eval,Literal.eval]⟩

def Long (d : ℕ) := 9 ≤ d ∧ (d%2 = 1 ∨ 18 ≤ d)

theorem long (hd : Long d) :
    ∃ (y : Word) (P : Assignment → Prop), y.length+8 = d ∧
      (∀ τ : Assignment, τ 1 = false → P τ) ∧
      ∀ a : Bool, Plain (head ++ a :: y) (fun τ => τ 0 = a ∧ P τ) := by
  unfold Long at hd
  by_cases he : d%2 = 1
  · refine ⟨tail ((d-9)/2),fun _ => True,?_,by simp,fun a => ?_⟩
    · rw [tail_length]
      omega
    exact (first_bit _ a).congr (by simp)
  obtain ⟨x,hx,h⟩ := bridge
  refine ⟨tail ((d-18)/2) ++ x,fun τ => τ 1 = false,?_,by simp,fun a => ?_⟩
  · rw [List.length_append,tail_length,hx]
    omega
  simpa only [List.append_assoc,List.cons_append] using (first_bit ((d-18)/2) a).append h

end Window

end Locks

end QGCT.Consistency
