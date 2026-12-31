module

public import QGCT.Consistency.CircuitFloor
public import QGCT.Consistency.Improvement

/-!
# Two sensitive coordinates in a fixed decoder context

The first four names are constrained to false by an external
guard. Only this guard is used below. It permits small control
words to assert either truth value without solving a satisfiability
problem during proof checking.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix QGCT.Deletion QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}


def dark : Assignment := fun _ => false

def Value (x : Word) (a : Bool) :=
  ∃ φ, Closed x φ ∧ ∀ τ, Agrees τ dark → CNF.eval τ φ = a

theorem Value.append (h : Value x a) (g : Value y b) : Value (x ++ y) (a && b) := by
  obtain ⟨φ,hx,h⟩ := h
  obtain ⟨ψ,hy,g⟩ := g
  exact ⟨_,hx.append hy,fun τ ht => by rw [CNF.eval_append,h _ ht,g _ ht]⟩

theorem Value.pre (h : Value x true) (g : Value y b) : Value (x ++ y) b := by
  simpa using h.append g

theorem Value.post (h : Value x a) (g : Value y true) : Value (x ++ y) a := by
  simpa using h.append g

def bit (x : Word) (i : ℕ) := x[i]?.getD false

def turn (x : Word) (i : ℕ) := x.set i (!(bit x i))

theorem turn_left (h : i < x.length) : turn (x ++ y) i = turn x i ++ y := by
  rw [turn,turn,List.set_append_left _ _ h,bit,List.getElem?_append_left h,bit]

theorem turn_right (h : x.length ≤ i) :
    turn (x ++ y) i = x ++ turn y (i-x.length) := by
  rw [turn,turn,List.set_append_right _ _ h,bit,List.getElem?_append_right h,bit]

def Active (x : Word) (i : ℕ) (a : Bool) :=
  i < x.length ∧ Value x a ∧ Value (turn x i) (!a)

theorem Active.before (h : Active x i a) (g : Value y true) : Active (x ++ y) i a := by
  refine ⟨by rw [List.length_append]; have := h.1; omega,h.2.1.post g,?_⟩
  rw [turn_left h.1]
  exact h.2.2.post g

theorem Active.after (h : Active y i a) (g : Value x true) :
    Active (x ++ y) (x.length+i) a := by
  refine ⟨by rw [List.length_append]; have := h.1; omega,g.pre h.2.1,?_⟩
  rw [turn_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact g.pre h.2.2

def Trigger (x : Word) (i d : ℕ) (e : Bool) :=
  if d = 0 then Active x i true ∧ bit x i = e
  else ∃ a, Active x i a ∧ Active x (i+d) a ∧ (bit x i ^^ bit x (i+d)) = e

theorem Trigger.bound (h : Trigger x i d e) : i+d < x.length := by
  unfold Trigger at h
  split at h
  · have := h.1.1
    omega
  obtain ⟨_,_,h,_⟩ := h
  exact h.1

theorem Trigger.before (h : Trigger x i d e) (g : Value y true) : Trigger (x ++ y) i d e := by
  have hh := h.bound
  have he {k} (hk : k < x.length) : bit (x ++ y) k = bit x k := by
    rw [bit,List.getElem?_append_left hk,bit]
  unfold Trigger at h ⊢
  rw [he hh,he (by omega : i < x.length)]
  split_ifs at *
  · exact ⟨h.1.before g,h.2⟩
  obtain ⟨a,h₁,h₂,ha⟩ := h
  exact ⟨a,h₁.before g,h₂.before g,ha⟩

theorem Trigger.after (h : Trigger y i d e) (g : Value x true) :
    Trigger (x ++ y) (x.length+i) d e := by
  have he (k) : bit (x ++ y) (x.length+k) = bit y k := by
    rw [bit,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,bit]
  unfold Trigger at h ⊢
  rw [Nat.add_assoc,he,he]
  split_ifs at *
  · exact ⟨h.1.after g,h.2⟩
  obtain ⟨a,h₁,h₂,ha⟩ := h
  exact ⟨a,h₁.after g,h₂.after g,ha⟩

end QGCT.Consistency.Fragment
