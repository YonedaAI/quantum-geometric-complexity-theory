module

public import QGCT.Consistency.GuardFree

/-!
# Checking single-name words and all their tested changes

The only variable in these fragments is zero. Checking the two
constant assignments therefore suffices for the universal
condition on every false outcome.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


def bright : Assignment := fun _ => true

def Sound (x : Word) :=
  Certified x ∧
    ((raw x).vars.all (· == 0) = true) ∧
    (CNF.eval bright (raw x) = true → check x = true)

instance : Decidable (Sound x) := by unfold Sound; infer_instance

theorem Sound.clean (h : Sound x) : Clean x (check x) := by
  refine ⟨h.1.value,?_⟩
  intro τ ht
  rw [(closed h.1.1).read] at ht
  have hz (i) (hi : i ∈ (raw x).vars) : i = 0 := of_decide_eq_true
    (by simpa using List.all_eq_true.mp h.2.1 i hi)
  cases he : τ 0
  · have hh : CNF.eval dark (raw x) = CNF.eval τ (raw x) :=
      CNF.eval_congr fun i hi => by rw [hz _ hi,he]; rfl
    exact hh.trans ht
  apply h.2.2
  have hh : CNF.eval bright (raw x) = CNF.eval τ (raw x) :=
    CNF.eval_congr fun i hi => by rw [hz _ hi,he]; rfl
  exact hh.trans ht

def Fit (d : ℕ) (e : Bool) (i : ℕ) (x : Word) :=
  i ≤ 9 ∧ i+d < x.length ∧ x.length ≤ i+d+11 ∧
    (d = 0 → x.length ≤ i+6 ∧ (e = true → i ≤ 2)) ∧
    Sound x ∧ Sound (turn x i) ∧ Sound (turn x (i+d)) ∧
    check (turn x i) = !(check x) ∧ check (turn x (i+d)) = !(check x) ∧
    (if d = 0 then check x = true ∧ bit x i = e
      else (bit x i ^^ bit x (i+d)) = e)

instance : Decidable (Fit d e i x) := by unfold Fit; infer_instance

theorem Fit.fire (h : Fit d e i x) : Fire x i d e := by
  obtain ⟨_,hi,_,_,hx,hy,hz,he,hb,h⟩ := h
  have h₁ : Move x i (check x) := ⟨by omega,hx.clean,he ▸ hy.clean⟩
  have h₂ : Move x (i+d) (check x) := ⟨hi,hx.clean,hb ▸ hz.clean⟩
  unfold Fire
  split_ifs at *
  · exact ⟨h.1 ▸ h₁,h.2⟩
  exact ⟨_,h₁,h₂,h⟩

end QGCT.Consistency.LocalBits
