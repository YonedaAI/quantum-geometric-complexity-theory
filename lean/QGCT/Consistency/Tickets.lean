module

public import QGCT.Consistency.Trigger

/-!
# Finite certificates of tolerance to one prescribed bit

Each record contains a coordinate and the complete binary word.
The verifier checks its original value and both one-bit changes,
including all frame boundaries. A prescribed site can either be
served inside the word or left far enough outside to be served
by an independent neutral clause.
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


def Certified (x : Word) :=
  (scan x).flatMap delimit = x ∧ (raw x).vars.all (· < 4) = true

instance : Decidable (Certified x) := by unfold Certified; infer_instance

def check (x : Word) := CNF.eval dark (raw x)

theorem Certified.value (h : Certified x) : Value x (check x) := by
  refine ⟨_,closed h.1,fun τ ht => ?_⟩
  exact CNF.eval_congr fun v hv => ht v (of_decide_eq_true (List.all_eq_true.mp h.2 v hv))

def Valid (d : ℕ) (e : Bool) (i : ℕ) (x : Word) :=
  i ≤ 9 ∧ i+d < x.length ∧ x.length ≤ i+d+11 ∧
  Certified x ∧ Certified (turn x i) ∧ Certified (turn x (i+d)) ∧
  check (turn x i) = !(check x) ∧ check (turn x (i+d)) = !(check x) ∧
  (if d = 0 then check x = true ∧ bit x i = e
    else (bit x i ^^ bit x (i+d)) = e)

instance : Decidable (Valid d e i x) := by unfold Valid; infer_instance

theorem Valid.trigger (h : Valid d e i x) : Trigger x i d e := by
  obtain ⟨_,hi,_,hx,hy,hz,he,hb,h⟩ := h
  have h₁ : Active x i (check x) := ⟨by omega,hx.value,he ▸ hy.value⟩
  have h₂ : Active x (i+d) (check x) := ⟨hi,hx.value,hb ▸ hz.value⟩
  unfold Trigger
  split_ifs at *
  · exact ⟨h.1 ▸ h₁,h.2⟩
  exact ⟨_,h₁,h₂,h⟩

def Allows (i : ℕ) (x : Word) (k : ℕ) (v : Bool) :=
  k+i+7 ≤ 15 ∨ 15+x.length+6 ≤ k+i ∨
    15 ≤ k+i ∧ x[k+i-15]? = some v

instance : Decidable (Allows i x k b) := by unfold Allows; infer_instance

def Verified (d : ℕ) (e : Bool) (xs : List (ℕ × String)) :=
  xs.all (fun u => decide (Valid d e u.1 (letters u.2))) = true ∧
  ∀ k : Fin (d+32), k.val ≠ 15 → k.val ≠ 15+d → ∀ v : Bool,
    xs.any (fun u => decide (Allows u.1 (letters u.2) k.val v)) = true

instance {xs : List (ℕ × String)} : Decidable (Verified d e xs) := by
  unfold Verified
  infer_instance

def Available (d : ℕ) (e : Bool) :=
  ∀ k < d+32, k ≠ 15 → k ≠ 15+d → ∀ v : Bool,
    ∃ i x, Valid d e i x ∧ Allows i x k v

theorem Verified.available {xs : List (ℕ × String)} (h : Verified d e xs) : Available d e := by
  intro k hk h₁ h₂ v
  obtain ⟨u,hu,hv⟩ := List.any_eq_true.mp (h.2 ⟨k,hk⟩ h₁ h₂ v)
  exact ⟨u.1,letters u.2,of_decide_eq_true (List.all_eq_true.mp h.1 u hu),of_decide_eq_true hv⟩

end QGCT.Consistency.Fragment
