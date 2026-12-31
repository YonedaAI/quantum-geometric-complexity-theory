module

public import QGCT.Consistency.Minority

/-!
# Certificates valid without a prefix guard

The marked word has a fixed truth value when the first few
names are all false. More strongly, every word certified false
is already impossible under every assignment. This removes
the overhead of explicitly pinning the first names.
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


def Clean (x : Word) (a : Bool) :=
  Value x a ∧ ∀ τ, CNF.eval τ (formula x) = true → a = true

theorem clean (h : Value x true) : Clean x true := ⟨h,fun _ _ => rfl⟩

theorem Clean.append (h : Clean x a) (g : Clean y b) : Clean (x ++ y) (a && b) := by
  refine ⟨h.1.append g.1,?_⟩
  obtain ⟨φ,hx,_⟩ := h.1
  intro τ ht
  rw [hx y,CNF.eval_append,Bool.and_eq_true] at ht
  rw [h.2 τ (by rw [hx.read]; exact ht.1),g.2 τ ht.2]
  rfl

theorem Clean.pre (h : Clean x true) (g : Clean y b) : Clean (x ++ y) b := by
  simpa using h.append g

theorem Clean.post (h : Clean x a) (g : Clean y true) : Clean (x ++ y) a := by
  simpa using h.append g

theorem truth (tag : BitString r) (h : Clean x a) :
    Locks.code tag ++ x ∈ Prefix.sat.language ↔ a = true := by
  obtain ⟨φ,hφ,hv⟩ := h.1
  have hp : Plain x (fun τ => CNF.eval τ φ = true) := ⟨φ,hφ,fun _ => Iff.rfl⟩
  exact pinned tag hp (fun τ ht => h.2 τ (by rwa [hφ.read])) (fun h =>
    ⟨dark,fun τ ht => (hv _ ht).trans h⟩)

theorem tracks {tag : BitString r} (h : Decodes f n e (Locks.code tag))
    (hl : (Locks.code tag).length+x.length = n) (hv : Clean x a) :
    f (Locks.code tag ++ x) = (a ^^ e) :=
  (show ∀ a b e : Bool, (b ≠ e ↔ a = true) → b = (a ^^ e) by decide) _ _ _
    ((h x (by rw [List.length_append,hl])).trans (truth tag hv))

def Move (x : Word) (i : ℕ) (a : Bool) :=
  i < x.length ∧ Clean x a ∧ Clean (turn x i) (!a)

theorem Move.before (h : Move x i a) (g : Clean y true) : Move (x ++ y) i a := by
  refine ⟨by rw [List.length_append]; have := h.1; omega,h.2.1.post g,?_⟩
  rw [turn_left h.1]
  exact h.2.2.post g

theorem Move.after (h : Move y i a) (g : Clean x true) :
    Move (x ++ y) (x.length+i) a := by
  refine ⟨by rw [List.length_append]; have := h.1; omega,g.pre h.2.1,?_⟩
  rw [turn_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact g.pre h.2.2

def Fire (x : Word) (i d : ℕ) (e : Bool) :=
  if d = 0 then Move x i true ∧ bit x i = e
  else ∃ a, Move x i a ∧ Move x (i+d) a ∧ (bit x i ^^ bit x (i+d)) = e

theorem Fire.bound (h : Fire x i d e) : i+d < x.length := by
  unfold Fire at h
  split at h
  · have := h.1.1
    omega
  obtain ⟨_,_,h,_⟩ := h
  exact h.1

theorem Fire.before (h : Fire x i d e) (g : Clean y true) : Fire (x ++ y) i d e := by
  have hh := h.bound
  have he {k} (hk : k < x.length) : bit (x ++ y) k = bit x k := by
    rw [bit,List.getElem?_append_left hk,bit]
  unfold Fire at h ⊢
  rw [he hh,he (by omega : i < x.length)]
  split_ifs at *
  · exact ⟨h.1.before g,h.2⟩
  obtain ⟨a,h₁,h₂,ha⟩ := h
  exact ⟨a,h₁.before g,h₂.before g,ha⟩

theorem Fire.after (h : Fire y i d e) (g : Clean x true) :
    Fire (x ++ y) (x.length+i) d e := by
  have he (k) : bit (x ++ y) (x.length+k) = bit y k := by
    rw [bit,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,bit]
  unfold Fire at h ⊢
  rw [Nat.add_assoc,he,he]
  split_ifs at *
  · exact ⟨h.1.after g,h.2⟩
  obtain ⟨a,h₁,h₂,ha⟩ := h
  exact ⟨a,h₁.after g,h₂.after g,ha⟩


end QGCT.Consistency.LocalBits
