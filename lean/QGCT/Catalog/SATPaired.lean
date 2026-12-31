module

public import QGCT.Catalog.SATThin

/-!
# Recover a whole rejecting address at each of eight cuts per bit

At offset r compare the crossing sequence there with that at the
same offset in the second name. Equal pairs on i and j would splice
to a path of two rejecting panel words from i to j. It suffices that
no such path joins distinct selected diagonal entries.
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

namespace Paired

structure Clear (M : MultiTapeTM k Bool Q) (p T S : ℕ) (R : Finset (Name d)) : Prop where
  runs : ∀ i ∈ R, M.ComputesInTimeAndSpace (sample p i i) [false] T S
  path : ∀ i ∈ R, ∀ j ∈ R, ∀ u, M.Computes (sample p i u) [false] →
    M.Computes (sample p u j) [false] → i = j

abbrev Offset (d : ℕ) := Fin (8*d)

def left (a : Offset d) := a.val+1
def right (p : ℕ) (a : Offset d) := 8*d+19+11*p+left a

def boundary (p : ℕ) (z : Bool × Offset d) :=
  if z.1 then right p z.2 else left z.2

theorem boundary_injective (p : ℕ) : Function.Injective (@boundary d p) := by
  rintro ⟨b,⟨i,hi⟩⟩ ⟨c,⟨j,hj⟩⟩ he
  cases b <;> cases c <;> simp [boundary,right,left] at he ⊢ <;> omega

theorem order (p : ℕ) (a : Offset d) :
    1 ≤ left a ∧ left a ≤ right p a ∧ right p a < span d p := by
  unfold right left span
  omega

variable (H : Clear M p T S R)

theorem combine {x y : List Bool} {H : M.ComputesInTimeAndSpace x [false] T S}
    {H' : M.ComputesInTimeAndSpace y [false] T S} {r : ℕ}
    (hl : x.length = y.length) (hr : 1 ≤ r) (hr' : r < x.length) (he : thin H r = thin H' r) :
    M.Computes (x.take r ++ y.drop r) [false] := by
  obtain ⟨h₁,h₂⟩ := H.runFrom_of_le le_rfl
  obtain ⟨h₃,h₄⟩ := H'.runFrom_of_le le_rfl
  exact cutAndPaste_computes M hl hr hr' h₁ h₂ h₃ h₄ (restore he)

def Clear.half (i : ↥R) (r : ℕ) := thin (H.runs _ i.property) r

theorem Clear.split (a : Offset d) (i : ↥R) :
    (H.half i (left a)).length = 0 → (H.half i (right p a)).length = 0 := by
  simp only [half,thin_length]
  exact ordered (order p a).1 (order p a).2.1

theorem Clear.determine (a : Offset d) {i j : ↥R}
    (h₁ : H.half i (left a) = H.half j (left a))
    (h₂ : H.half i (right p a) = H.half j (right p a)) : i = j := by
  obtain ⟨ho,hm,hl⟩ := order p a
  have hh := (sample_length p i.val i.val).trans (sample_length p j.val j.val).symm
  rw [← sample_length p i.val i.val] at hl
  have ha := combine hh ho (hm.trans_lt hl) h₁
  have hb := combine hh (ho.trans hm) hl h₂
  let t := left a / 8
  have ht : t ≤ d := by unfold t left; omega
  have hu : 8*t ≤ left a := by unfold t; omega
  have hv : left a ≤ 8*t+7 := by unfold t; omega
  obtain ⟨u,hi,hj⟩ := join i.val j.val ht
  rw [splice_left ht hu hv hi hj] at ha
  rw [right,splice_right ht hu hv hi hj] at hb
  exact Subtype.ext (H.path _ i.property _ j.property u hb ha)

variable [Fintype Q]

def Clear.both (a : Offset d) (i : ↥R) : List (CanonicalSnapshot k Q (min S (k*(T+1)))) :=
  pack (small_card _ _) (mark (H.half i (left a)) (H.half i (right p a)))

theorem Clear.injective (a : Offset d) : Function.Injective (H.both a) := by
  intro i j h
  obtain ⟨hl,hr⟩ := decode (small_card _ _) h (H.split _ _) (H.split _ _)
  exact H.determine a hl hr

theorem Clear.length (a : Offset d) (i : ↥R) :
    (H.both a i).length = ∑ z : Bool,
      crossingCount M (sample p i.val i.val) T (boundary p (z,a)) := by
  simp only [both,pack_length,mark,List.length_append,half,thin_length,Fintype.sum_bool,
    boundary,ite_true,Bool.false_eq_true,ite_false]
  exact Nat.add_comm _ _

theorem Clear.moves (i : ↥R) :
    ∑ a : Offset d, (H.both a i).length ≤ moveStepCount M (sample p i.val i.val) T := by
  have hu := sum_crossingCount_le_moveStepCount M (sample p i.val i.val) T
    (univ.image (@boundary d p))
  rw [sum_image (boundary_injective p).injOn,Fintype.sum_prod_type,sum_comm] at hu
  simpa only [length] using hu

end Paired

end QGCT.Catalog.Split
