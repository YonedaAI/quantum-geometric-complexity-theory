module

public import QGCT.Quantum.PairedReverse

/-!
# Giving an external endpoint either prescribed incident arc
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Bridge Equiv.Perm

variable {m k : ℕ} {J : Type} {D X : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {key : Fin (m*m) → Fin (m*m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

def side (A : Device D X p R S read) (hq : q ∉ D) (hd : d ∉ insert q D)
    (z : BitString (m*m)) : Device (insert d (insert q D)) X p R S read where
  graph s x := addPoint D (D.erase p) (A.graph s x) p q d z
  sub := A.sub.trans ((subset_insert _ _).trans (subset_insert _ _))
  backup := mem_insert_of_mem (mem_insert_of_mem A.backup)
  clean := A.clean
  spans _ _ := (accept_point A.backup hq hd (erase_subset _ _)).trans (A.spans _ _)
  data s x i j hi hj := by
    have := A.data s x i j hi hj
    have := A.clean
    have := A.sub hi
    have := A.sub hj
    simp only [mem_insert] at hd
    unfold addPoint
    grind
  constant s t x y j _ := by simp [addPoint]
  input s x y i j hi hj h := by
    have := A.input s x y i j
    have := A.constant s s x y j
    simp only [mem_insert] at hi
    unfold addPoint
    grind
  program s t x i j hi hj h hl := by
    have : i ∈ D → j ∈ D → (A.graph s x i j ↔ A.graph t x i j) :=
      fun ha hb => A.program s t x i j ha hb h hl
    have := A.constant s t x x j
    simp only [mem_insert] at hi
    unfold addPoint
    grind

lemma side_bit (A : Device D X p R S read) (hq : q ∉ D) (hd : d ∉ insert q D)
    (z : BitString (m*m)) (ha : a ∈ D) (hn : a ≠ p) :
    ∀ s x, ((side A hq hd z).graph s x a q ↔ z (edge a q) = true) ∧
      ((side A hq hd z).graph s x q a ↔ z (edge q a) = true) := by
  intro s x
  have := A.backup
  simp only [mem_insert] at hd
  simp only [side,addPoint,mem_insert,mem_erase]
  grind

lemma side_keep (A : Device D X p R S read) (hq : q ∉ D) (hd : d ∉ insert q D)
    (z : BitString (m*m)) (ha : a ∈ D) (hn : a ≠ p) (hb : b ∈ D) :
    ∀ s x, (side A hq hd z).graph s x a b ↔ A.graph s x a b := by
  intro s x
  simp only [mem_insert] at hd
  simp only [side,addPoint]
  grind

def recorded (A : Device D X p R S read) (key : Fin (m*m) → Fin (m*m))
    (z : BitString (m*m)) :=
  ∀ i ∈ S, ∃ a ∈ D, ∃ b ∈ D, a ≠ p ∧ (a,b) ∉ R ∧ key i = edge a b ∧
    ∀ s x, A.graph s x a b ↔ z (edge a b) = true

def widen (A : Device D X p R S read) (i : Fin (m*m)) :
    Device D X p R (insert i S) read where
  graph := A.graph
  sub := A.sub
  backup := A.backup
  clean := A.clean
  spans := A.spans
  data := A.data
  constant := A.constant
  input := A.input
  program s t x a b ha hb h hl := A.program s t x a b ha hb h
    (fun he => hl (mem_insert_of_mem he))

variable {B : Device D X p (insert (a,b) R) S read}

lemma update_record {E : Finset (Fin m)} {i : Fin (m*m)}
    (h : recorded B key z) (C : Device E X p R (insert i S) read)
    (hs : D ⊆ E)
    (keep : ∀ x ∈ D, ∀ y ∈ D, x ≠ p → (x,y) ≠ (a,b) →
      ∀ s w, C.graph s w x y ↔ B.graph s w x y)
    (add : ∃ x ∈ E, ∃ y ∈ E, x ≠ p ∧ (x,y) ∉ R ∧ key i = edge x y ∧
      ∀ s w, C.graph s w x y ↔ z (edge x y) = true) :
    recorded C key z := by
  intro l hl
  rcases mem_insert.mp hl with rfl | hl
  · exact add
  obtain ⟨x,hx,y,hy,hn,hm,he,hv⟩ := h l hl
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_insert.mpr hm)
  exact ⟨x,hs hx,y,hs hy,hn,h₂,he,fun s w => (keep x hx y hy hn h₁ s w).trans (hv s w)⟩

end QGCT.Quantum.Paired
