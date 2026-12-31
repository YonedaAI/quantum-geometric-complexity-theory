module

public import QGCT.Consistency.Polarity

/-!
# One bit per crossing to synchronize arbitrary binary outputs

A nondecreasing sequence of c integers between zero and K
is determined by the set of c shifted positions in K+c places.
The first K indicators are sent once per boundary. The remaining
c indicators fit inside the output component of the existing
one-bit snapshot alphabet.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


variable {c : ℕ} {f g : Fin c → ℕ}

def position (f : Fin c → ℕ) (i : Fin c) := i.val + f i

def marked (f : Fin c → ℕ) (j : ℕ) : Bool := decide (∃ i, position f i = j)

def cursor (K : ℕ) (f : Fin c → ℕ) : BitString K := fun i => marked f i.val

def pulse (K : ℕ) (f : Fin c → ℕ) : BitString c := fun i => marked f (K+i.val)

theorem increasing (hm : Monotone f) : StrictMono (position f) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (hm hij.le)

theorem recover {i : Fin c} (hle : ∀ i, f i ≤ K)
    (hl : cursor K f = cursor K g) (hh : pulse K f = pulse K g) :
    ∃ j, position g j = position f i := by
  have hpos : marked f (position f i) = true := by
    exact decide_eq_true ⟨i,rfl⟩
  have he : marked f (position f i) = marked g (position f i) := by
    by_cases h : position f i < K
    · exact congrFun hl ⟨_,h⟩
    have h' : position f i - K < c := by
      unfold position
      have := hle i
      omega
    have ht := congrFun hh ⟨_,h'⟩
    simpa only [pulse,Nat.add_sub_of_le (le_of_not_gt h)] using ht
  rw [he] at hpos
  exact of_decide_eq_true hpos

theorem one_way (i : Fin c) (hf : Monotone f) (hg : Monotone g)
    (hle : ∀ i, f i ≤ K) (hl : cursor K f = cursor K g) (hh : pulse K f = pulse K g)
    (h : ∀ j, j < i → f j = g j) : g i ≤ f i := by
  by_contra! hu
  obtain ⟨j,hj⟩ := recover (i := i) hle hl hh
  have hji : j < i := (increasing hg).lt_iff_lt.mp <| by
    rw [hj]
    exact Nat.add_lt_add_left hu i.val
  have he : position f j = position f i := by rw [← hj]; unfold position; rw [h j hji]
  exact ((increasing hf) hji).ne he

theorem synchronize (hf : Monotone f) (hg : Monotone g)
    (hf' : ∀ i, f i ≤ K) (hg' : ∀ i, g i ≤ K)
    (hl : cursor K f = cursor K g) (hh : pulse K f = pulse K g) : f = g := by
  funext i
  obtain ⟨i,hi⟩ := i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he (j : Fin c) (h : j < ⟨i,hi⟩) : f j = g j := ih _ h _
    exact Nat.le_antisymm
      (one_way _ hg hf hg' hl.symm hh.symm (fun j h => (he j h).symm))
      (one_way _ hf hg hf' hl hh he)

end QGCT.Consistency.Messages
