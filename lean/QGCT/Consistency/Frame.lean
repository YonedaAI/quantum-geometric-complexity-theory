module

public import QGCT.Consistency.Syntax
public import QGCT.Catalog.SATPathSAT

/-!
# A fixed binary preamble before the two long names

The sixteen crossing positions at each information level survive
any fixed preamble. The only adaptation to the crossing bound is
a translation of each cut by the length of this preamble.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split

namespace Frame

variable {w : Word} {i l : Name d} {a' : Position d} {R : Finset (Name d)}
  {h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {N : MultiTapeNTM k Bool Q}

def entry (w : Word) (p : ℕ) (i l : Name d) := w ++ sample p i l

def mark (w : Word) (p : ℕ) (a : Position d) := w.length + cut p a

@[simp] theorem length (w : Word) (p : ℕ) (i l : Name d) :
    (entry w p i l).length = w.length + span d p := by simp [entry]

theorem injective (w : Word) (p : ℕ) : Function.Injective (@mark d w p) :=
  fun _ _ he => cut_inj p (Nat.add_left_cancel he)

theorem bounds (w : Word) (p : ℕ) (a : Position d) :
    1 ≤ mark w p a ∧ mark w p a < w.length + span d p := by
  have := cut_bounds p a
  unfold mark
  omega

theorem splice (w : Word) (p : ℕ) (hs : side a' i = side a' l) :
    (entry w p i i).take (mark w p a') ++ (entry w p l l).drop (mark w p a') =
      entry w p i l := by
  rw [entry,entry,entry,mark,List.take_length_add_append,List.drop_length_add_append,
    List.append_assoc,side_splice p hs]

theorem mixed (hh : side a' i = side a' l)
    (A : Paths.Record N (entry w p i i) T S) (B : Paths.Record N (entry w p l l) T S)
    (he : A.label (mark w p a') = B.label (mark w p a')) : N.Accepts (entry w p i l) := by
  have heq := splice w p hh
  have hl : ((entry w p i i).take (mark w p a')).length = mark w p a' := by
    rw [List.length_take,length,min_eq_left (bounds w p a').2.le]
  refine Paths.splice (bounds w p a').1 (Trail.from_left ?_ ?_) (Trail.from_right ?_ ?_) A B he
  · rw [length,length]
  · rw [← heq,List.take_left' hl]
  · rw [length,length]
  · rw [← heq,List.drop_left' hl]


end Frame

end QGCT.Consistency
