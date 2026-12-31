module

public import QGCT.Quantum.CounterEntropyHistory

/-!
# Recognizing genuine nonlinear gates by independent operand toggles
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {P Q : (J → Bool) → Bool} {i j : J}
    {a a' : J → Bool} {b : Bool} {A B S : Finset J}

structure Fork (P Q : (J → Bool) → Bool) (A : Finset J) (j : J) : Prop where
  left : ∀ i ∈ A, ∀ x, P (Echo.flip x i) ≠ P x ∧ Q (Echo.flip x i) = Q x
  right : ∀ x, P (Echo.flip x j) = P x ∧ Q (Echo.flip x j) ≠ Q x

lemma bond_open (h : Q a ≠ b) : bond b P Q a = P a := by
  unfold bond combine
  cases b <;> cases e : Q a <;> simp_all

lemma bond_closed (h : Q a = b) : bond b P Q a = b := by
  unfold bond combine
  rw [h]
  cases b <;> simp

lemma bond_comm (b : Bool) (P Q : (J → Bool) → Bool) :
    bond b P Q = bond b Q P := by
  funext x
  cases b <;> simp [bond,combine,Bool.and_comm,Bool.or_comm]

lemma toggle_exists (h : ∀ x, P (Echo.flip x i) ≠ P x) (b : Bool) :
    ∃ x, P x = b := by
  let x := origin J
  by_cases he : P x = b
  · exact ⟨x,he⟩
  refine ⟨Echo.flip x i,?_⟩
  have ht := h x
  cases hv : P x <;> cases hw : P (Echo.flip x i) <;> cases b <;> simp_all

lemma Fork.change (h : Fork P Q A j) (hi : i ∈ A) (he : Q a ≠ b) :
    bond b P Q (Echo.flip a i) ≠ bond b P Q a := by
  obtain ⟨e₁,e₂⟩ := h.left _ hi a
  rw [bond_open (e₂ ▸ he : Q (Echo.flip a i) ≠ b),bond_open he]
  exact e₁

lemma Fork.nonaffine (h : Fork P Q A j) (ha : A.Nonempty) (b : Bool) :
    ¬Affine (bond b P Q) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨x,hx⟩ := toggle_exists (fun x => (h.right x).2) b
  have he : Q (Echo.flip x j) ≠ b := hx ▸ (h.right x).2
  intro e
  have hd := e.toggle i (h.change hi he) x
  exact hd ((bond_closed ((h.left _ hi x).2.trans hx)).trans (bond_closed hx).symm)

lemma Fork.new_right (h : Fork P Q A j) (ha : A.Nonempty) (b : Bool) :
    ¬Unary Q (bond b P Q) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨x,hx⟩ := toggle_exists (fun x => (h.right x).2) (!b)
  have he : Q x ≠ b := by rw [hx];simp
  exact fun e => h.change hi he (e _ _ (h.left _ hi x).2)

lemma Fork.new_left (h : Fork P Q A j) (ha : A.Nonempty) (b : Bool) :
    ¬Unary P (bond b P Q) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨x,hx⟩ := toggle_exists (fun x => (h.left _ hi x).1) (!b)
  have he : P x ≠ b := by rw [hx];simp
  obtain ⟨e₁,e₂⟩ := h.right x
  intro u
  have h' := u _ _ e₁
  rw [bond_comm,bond_open (e₁ ▸ he : P (Echo.flip x j) ≠ b),bond_open he] at h'
  exact e₂ h'


end QGCT.Quantum.CounterEntropy
