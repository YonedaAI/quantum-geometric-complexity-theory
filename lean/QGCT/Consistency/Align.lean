module

public import QGCT.Consistency.Neutral
public import QGCT.Consistency.Palette

/-!
# Fitting a local certificate to a sparse assignment

A window runs from fifteen positions before the first variable
to sixteen after the second. For a gap at most twenty-four it
contains at most one marked site. The selected fragment is either
compatible with this site or leaves it to a neutral filler.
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

theorem available (hd : d ≤ 24) (e : Bool) : Available d e := by
  have hh : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap0 e
  · exact gap1 e
  · exact gap2 e
  · exact gap3 e
  · exact gap4 e
  · exact gap5 e
  · exact gap6 e
  · exact gap7 e
  · exact gap8 e
  · exact gap9 e
  · exact gap10 e
  · exact gap11 e
  · exact gap12 e
  · exact gap13 e
  · exact gap14 e
  · exact gap15 e
  · exact gap16 e
  · exact gap17 e
  · exact gap18 e
  · exact gap19 e
  · exact gap20 e
  · exact gap21 e
  · exact gap22 e
  · exact gap23 e
  · exact gap24 e

variable {R : Marks}

theorem compatible (hd : d ≤ 24) (hi : p+15 ∉ R.sites) (hj : p+15+d ∉ R.sites)
    (e : Bool) :
    ∃ i x, Valid d e i x ∧
      ∀ k < d+32, p+k ∈ R.sites → Allows i x k (R.want (p+k)) := by
  by_cases hm : ∃ k < d+32, p+k ∈ R.sites
  · obtain ⟨k,hk,h⟩ := hm
    obtain ⟨i,x,hx,hh⟩ := available hd e k hk (by rintro rfl; contradiction)
      (by rintro rfl; rw [←Nat.add_assoc] at h; contradiction) (R.want (p+k))
    refine ⟨i,x,hx,fun l hl hu => ?_⟩
    have hv := R.only h hu (by omega) (by omega)
    rwa [show l = k by omega]
  obtain ⟨i,x,hx,_⟩ := available hd e 0 (by omega) (by decide) (by omega) false
  exact ⟨i,x,hx,fun k hk hu => False.elim (hm ⟨k,hk,hu⟩)⟩

structure Placement (R : Marks) (i d : ℕ) (e : Bool) where
  x : Word
  pos : ℕ
  offset : ℕ
  site : pos+offset = i
  left : offset ≤ 9
  right : x.length ≤ offset+d+11
  start : Stops R pos
  stop : Starts R (pos+x.length)
  fits : Matches R pos x
  trigger : Trigger x offset d e

theorem placed (hd : d ≤ 24) (hi : i ∉ R.sites) (hj : i+d ∉ R.sites)
    (hm : 15 ≤ i) (e : Bool) : Nonempty (Placement R i d e) := by
  let p := i-15
  have he : p+15=i := by unfold p; omega
  obtain ⟨l,x,hv,hh⟩ := compatible (R := R) (p := p) hd (by rwa [he]) (by rwa [he]) e
  have hl := hv.1
  have hx := hv.2.2.1
  have hu (k) (hk : k ∈ R.sites) :
      k+7 ≤ i-l ∨ i-l+x.length+6 ≤ k ∨
        i-l ≤ k ∧ x[k-(i-l)]? = some (R.want k) := by
    by_cases h : p ≤ k ∧ k-p < d+32
    · specialize hh (k-p) h.2 (by rw [Nat.add_sub_of_le h.1]; exact hk)
      rw [Nat.add_sub_of_le h.1] at hh
      rcases hh with h|h|⟨h,hg⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      exact Or.inr (Or.inr ⟨by omega,by rwa [show k-(i-l) = k-p+l-15 by omega]⟩)
    omega
  refine ⟨x,i-l,l,by omega,hl,hx,?_,?_,?_,hv.trigger⟩
  · intro k hk h
    have := hu k hk
    omega
  · intro k hk h
    have := hu k hk
    rcases this with hh|hh|⟨_,hh⟩
    · omega
    · exact hh
    have : k-(i-l) < x.length := List.getElem?_eq_some_iff.mp hh |>.choose
    omega
  intro k hk h
  rcases hu _ h with hh|hh|⟨_,hh⟩
  · omega
  · omega
  rwa [show i-l+k-(i-l) = k by omega] at hh

end QGCT.Consistency.Fragment
