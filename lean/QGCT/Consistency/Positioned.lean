module

public import QGCT.Consistency.LocalRows

/-!
# Placing a tested word between two neutral regions

The selected local row simultaneously fits every mark in its
interior and makes the adjacent neutral regions legal at their
boundaries. Outside the inspected window there is no further
condition.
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


variable {R : Pattern}

structure Position (R : Pattern) (i d : ℕ) (e : Bool) where
  x : Word
  pos : ℕ
  offset : ℕ
  site : pos+offset = i
  left : offset ≤ 9
  right : x.length ≤ offset+d+11
  start : Ends R pos
  stop : Begins R (pos+x.length)
  fits : AgreesAt R pos x
  fire : Fire x offset d e

theorem placed (hd : d ≤ 15) (hi : i ∉ R.sites) (hj : i+d ∉ R.sites)
    (hm : 12 ≤ i) (e : Bool) :
    ∃ X : Position R i d e, d = 0 → X.x.length ≤ X.offset+6 ∧ (e = true → X.offset ≤ 2) := by
  let p := i-12
  obtain ⟨l,x,hv,ha⟩ := (ready hd e).1 R p
  have hl := hv.1
  have hx := hv.2.2.1
  have ht (k) (hk : k ∈ R.sites) (h₁ : i-l ≤ k+3) (h₂ : k ≤ i-l+x.length) :
      (k+1 = i-l → R.want k = false) ∧ (k+3 = i-l → R.want k = true) ∧
      (k = i-l+x.length → R.want k = true) ∧
      (i-l ≤ k → k < i-l+x.length → x[k-(i-l)]? = some (R.want k)) := by
    have hp : p+12 = i := by unfold p; omega
    have hk' : p+(k-p)=k := by omega
    have hu := ha (k-p) (by omega) (by rwa [hk'])
    rw [hk'] at hu
    rcases hu with hh|hh|⟨hu,hv,hw,hh⟩
    · exact (hi (by rwa [←show k = i by omega])).elim
    · exact (hj (by rwa [←show k = i+d by omega])).elim
    refine ⟨fun h => hu (by omega),fun h => hv (by omega),fun h => hw (by omega),?_⟩
    intro h h'
    rw [show k-(i-l) = k-p+l-12 by omega]
    exact hh (by omega) (by omega)
  refine ⟨⟨x,i-l,l,by omega,hl,hx,?_,?_,?_,hv.fire⟩,hv.2.2.2.1⟩
  · intro k hk
    exact ⟨fun h => (ht k hk (by omega) (by omega)).1 h,
      fun h => (ht k hk (by omega) (by omega)).2.1 h⟩
  · intro hk
    exact (ht _ hk (by omega) le_rfl).2.2.1 rfl
  intro k hk h
  have := (ht _ h (by omega) (by omega)).2.2.2 (by omega) (by omega)
  rwa [Nat.add_sub_cancel_left] at this

end QGCT.Consistency.LocalBits
