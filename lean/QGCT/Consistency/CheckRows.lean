module

public import QGCT.Consistency.Intervals

/-!
# Kernel-checkable coverage of all separated local prescriptions

Each column stores two sets of permissible rows, represented by
their binary digits. At a marked position we intersect with the
corresponding set and skip the next eleven positions. At an
unmarked position we leave the set unchanged. The soundness
theorem produces a single surviving row for the whole window.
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


abbrev Column := ℕ × ℕ

def select (a : Column) (b : Bool) := if b then a.2 else a.1

def checkRows : ℕ → List Column → ℕ → Bool
  | 0, _, m => decide (m ≠ 0)
  | _+1, [], m => decide (m ≠ 0)
  | n+1, a::t, m =>
    checkRows n t m &&
    checkRows n (t.drop 11) (m &&& a.1) &&
    checkRows n (t.drop 11) (m &&& a.2)

def Pass (R : Pattern) (p : ℕ) (T : List Column) (m : ℕ) :=
  ∃ i, m.testBit i = true ∧ ∀ k a, T[k]? = some a → p+k ∈ R.sites →
    (select a (R.want (p+k))).testBit i = true

theorem empty_pass (R : Pattern) (p : ℕ) (hm : m ≠ 0) : Pass R p [] m := by
  by_contra h
  apply hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  exact fun hi => h ⟨i,hi,by simp⟩

theorem checkRows_sound (R : Pattern) (p : ℕ) (T : List Column) (hn : T.length ≤ n)
    (h : checkRows n T m = true) : Pass R p T m := by
  induction n generalizing p T m with
  | zero =>
    have ht : T = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst T
    exact empty_pass R p (of_decide_eq_true h)
  | succ n ih =>
    cases T with
    | nil => exact empty_pass R p (of_decide_eq_true h)
    | cons a t =>
      rw [List.length_cons] at hn
      simp only [checkRows,Bool.and_eq_true] at h
      by_cases hp : p ∈ R.sites
      swap
      · obtain ⟨i,hi,hh⟩ := ih (p+1) t (by omega) h.1.1
        refine ⟨i,hi,?_⟩
        rintro (_|k) u hu hk
        · exact (hp hk).elim
        rw [show p+k.succ = p+1+k by omega] at hk ⊢
        exact hh k _ hu hk
      have hs : checkRows n (t.drop 11) (m &&& select a (R.want p)) = true := by
        unfold select
        split
        · exact h.2
        exact h.1.2
      obtain ⟨i,hi,hh⟩ := ih (p+12) (t.drop 11) (by rw [List.length_drop]; omega) hs
      rw [Nat.testBit_and,Bool.and_eq_true] at hi
      refine ⟨i,hi.1,?_⟩
      rintro (_|k) u hu hk
      · have hu' : a = u := Option.some.inj hu
        subst u
        exact hi.2
      have ht := R.apart p hp _ hk (by omega)
      rw [show p+k.succ = p+12+(k-11) by omega] at hk ⊢
      exact hh _ _ (by rw [List.getElem?_drop,show 11+(k-11) = k by omega]; exact hu) hk

end QGCT.Consistency.LocalBits
