module

public import QGCT.Catalog.SATPathReplay

/-!
# Counting all cuts on one nondeterministic branch

The same accepting trajectory is used at every boundary. Canonical
snapshot compression preserves the length of each crossing word.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

def moves (a : Cfg k Bool Q x) : List (MultiTapeTM k Bool Q) → ℕ
  | [] => 0
  | M :: l => Coins.moved M a + moves (M.step a) l

theorem moves_le (a : Cfg k Bool Q x) (l : List (MultiTapeTM k Bool Q)) :
    moves a l ≤ l.length := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons M l ih =>
    rw [moves,List.length_cons,add_comm _ 1]
    exact add_le_add (by unfold Coins.moved; split <;> omega) (ih _)

variable {I : Type} [Fintype I] {f : I → ℕ}

theorem sum_scan (hf : Function.Injective f) (a : Cfg k Bool Q x)
    (l : List (MultiTapeTM k Bool Q)) :
    ∑ i, (scan (f i) a l).length ≤ moves a l := by
  induction l generalizing a with
  | nil => simp [scan,moves]
  | cons M l ih =>
    simp only [scan,List.length_append,sum_add_distrib,moves]
    exact add_le_add (Coins.sum_jump hf _ _) (ih _)

def Record.steps (A : Record N x T S) := moves (N.initCfg x) A.run

theorem Record.steps_le (A : Record N x T S) : A.steps ≤ T :=
  (moves_le _ _).trans A.time

theorem Record.length (A : Record N x T S) (p : ℕ) :
    (A.label p).length = (scan p (N.initCfg x) A.run).length :=
  Coins.pack_length (A.bounded p)

theorem Record.crossings (A : Record N x T S) (hf : Function.Injective f) :
    ∑ i, (A.label (f i)).length ≤ A.steps := by
  simp only [A.length]
  exact sum_scan hf _ _

theorem mixed {i j : Name d} {u : Position d} (hh : Split.side u i = Split.side u j)
    (A : Record N (sample p i i) T S) (B : Record N (sample p j j) T S)
    (he : A.label (cut p u) = B.label (cut p u)) : N.Accepts (sample p i j) := by
  have heq := side_splice p hh
  have hl : ((sample p i i).take (cut p u)).length = cut p u := by
    rw [List.length_take,sample_length,min_eq_left (cut_bounds p u).2.le]
  refine splice (cut_bounds p u).1 (from_left ?_ ?_) (from_right ?_ ?_) A B he
  · rw [sample_length,sample_length]
  · rw [← heq,List.take_left' hl]
  · rw [sample_length,sample_length]
  · rw [← heq,List.drop_left' hl]


end Paths

end QGCT.Catalog.Split
