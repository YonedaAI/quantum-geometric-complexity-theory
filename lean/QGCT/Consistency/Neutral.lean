module

public import QGCT.Consistency.Masking

/-!
# Filling the remaining positions of a restriction

Choose one marked position in an interval, place the data bit
in the middle of a three-bit unit, and recurse on both sides.
The separation guarantees enough space on either side.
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


variable {R : Marks}

theorem Marks.only (R : Marks) (hi : i ∈ R.sites) (hj : j ∈ R.sites)
    (h₁ : i ≤ j+55) (h₂ : j ≤ i+55) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (h₂.not_gt (R.apart i hi j hj h)).elim
  · exact h
  exact (h₁.not_gt (R.apart j hj i hi h)).elim

theorem center (hk : k ∈ R.sites) (hl : 1 ≤ k) :
    Matches R (k-1) [true,R.want k,false] := by
  intro i hi hm
  simp only [List.length_cons,List.length_nil] at hi
  have hh := R.only hk hm (by omega) (by omega)
  rw [show i = 1 by omega,show k-1+1=k by omega]
  rfl

theorem neutral (hp : Starts R p) (hq : Stops R q) (hl : p+5 ≤ q) :
    ∃ x : Word, p+x.length = q ∧ Matches R p x ∧ Value x true := by
  suffices ∀ n p q : ℕ, q-p = n → Starts R p → Stops R q → p+5 ≤ q →
      ∃ x : Word, p+x.length = q ∧ Matches R p x ∧ Value x true from
    this _ _ _ rfl hp hq hl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hn hp hq hl
    by_cases he : ∃ k ∈ R.sites, p ≤ k ∧ k < q
    swap
    · obtain ⟨x,hx,hv⟩ := flexible (n := q-p) (by omega)
      exact ⟨x,by omega,fun i hi hm => False.elim (he ⟨_,hm,by omega,by omega⟩),hv⟩
    obtain ⟨k,hk,h₁,h₂⟩ := he
    have hu := hp k hk h₁
    have hv := hq k hk h₂
    have hleft : Stops R (k-1) := by
      intro i hi h
      have := R.apart i hi k hk (by omega)
      omega
    have hright : Starts R (k+2) := by
      intro i hi h
      have := R.apart k hk i hi (by omega)
      omega
    obtain ⟨x,hx,hxm,hxa⟩ := ih (k-1-p) (by omega) _ _ rfl hp hleft (by omega)
    obtain ⟨y,hy,hym,hya⟩ := ih (q-(k+2)) (by omega) _ _ rfl hright hq (by omega)
    have hm := (hxm.append (center hk (by omega)) hx).append hym (by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega)
    exact ⟨_,by simp only [List.length_append,List.length_cons,List.length_nil]; omega,
      hm,(hxa.pre (one _)).pre hya⟩

end QGCT.Consistency.Fragment
