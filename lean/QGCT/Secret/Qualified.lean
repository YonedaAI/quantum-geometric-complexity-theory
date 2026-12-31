module

public import QGCT.Secret.Parity
public import Mathlib.Data.Fintype.Sigma

/-!
# Additive shares on qualified sets

Use a common Boolean secret coordinate. In each generating
set every participant except one pivot receives a fresh
independent bit. The pivot receives the XOR of the secret
and all those fresh bits. Each coalition that contains the
set therefore recovers the secret by taking parity.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


namespace Qualified

variable {M : Set α → Prop} {T : ι → Set α}


def Generates (M : Set α → Prop) (T : ι → Set α) :=
  ∀ S, M S ↔ ∃ t, T t ⊆ S

structure Pivots (T : ι → Set α) where
  root : ι → α
  mem : ∀ t, root t ∈ T t

theorem Generates.pivots (h : Generates M T) (he : ¬ M ∅) : Nonempty (Pivots T) := by
  have hh (t) : ∃ i, i ∈ T t := by
    by_contra! hn
    exact he ((h ∅).mpr ⟨t,fun i hi => (hn i hi).elim⟩)
  choose u hu using hh
  exact ⟨⟨u,hu⟩⟩

abbrev Slots (T : ι → Set α) (i : α) := {t : ι // i ∈ T t}

abbrev Extra (p : Pivots T) (t : ι) := {i : α // i ∈ T t ∧ i ≠ p.root t}

abbrev Index (p : Pivots T) := Option (Σ t, Extra p t)

variable {p : Pivots T}

def pads (a : Index p ↪ Fin n) (t : ι) : Extra p t ↪ Fin n where
  toFun i := a (some ⟨t,i⟩)
  inj' := by
    intro i j he
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj (a.injective he))).2

variable [Fintype α]

def piece (a : Index p ↪ Fin n) (t : ι) (i : α) (h : i ∈ T t) (x : BitString n) : Bool :=
  if hn : i = p.root t then x (a none) ^^ parity (pads a t) x
  else x (pads a t ⟨i,h,hn⟩)

def share (a : Index p ↪ Fin n) (l : ∀ i, Slots T i ↪ Fin j)
    (i : α) (x : BitString n) : BitString j :=
  Function.extend (l i) (fun t => piece a t.val i t.property x) (fun _ => false)

theorem share_at (a : Index p ↪ Fin n) (l : ∀ i, Slots T i ↪ Fin j) (i : α)
    (t : ι) (hi : i ∈ T t) (x : BitString n) :
    share a l i x (l i ⟨t,hi⟩) = piece a t i hi x :=
  (l i).injective.extend_apply _ _ _

theorem visible (a : Index p ↪ Fin n) (l : ∀ i, Slots T i ↪ Fin j)
    {S : Set α} {x y : BitString n} {t : ι} (ht : T t ⊆ S)
    (he : ∀ i ∈ S, share a l i x = share a l i y) : x (a none) = y (a none) := by
  have hm (i : α) (hi : i ∈ T t) : piece a t i hi x = piece a t i hi y := by
    rw [← share_at a l,← share_at a l,he i (ht hi)]
  have hh (i : Extra p t) : x (pads a t i) = y (pads a t i) := by
    have h := hm i.val i.property.1
    simpa [piece,i.property.2] using h
  have hp : parity (pads a t) x = parity (pads a t) y := by
    unfold parity
    simp_rw [hh]
  have h := hm (p.root t) (p.mem t)
  simpa [piece,hp] using h

end Qualified

end QGCT.Secret