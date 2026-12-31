module

public import QGCT.Catalog.SATPaired

/-!
# Charge the entire interval between matching data bits

The paired cuts use the two variable-length blocks. Every unused
cut between the blocks independently carries a full address. Their
combined number is exactly the distance between matching data bits.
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

abbrev Middle (p : ℕ) := Fin (19+11*p)
abbrev Slot (d p : ℕ) := Offset d ⊕ Middle p

def center (d : ℕ) (a : Middle p) := 8*d + a.val+1

def place (d p : ℕ) : ((Bool × Offset d) ⊕ Middle p) → ℕ :=
  Sum.elim (boundary p) (center d)

theorem apart (a : Bool × Offset d) (r : Middle p) :
    boundary p a ≠ center d r := by
  rcases a with ⟨b,i⟩
  cases b <;> simp [boundary,center,left,right] <;> omega

theorem place_injective (d p : ℕ) : Function.Injective (place d p) := by
  intro x y he
  cases x <;> cases y <;> simp [place] at he ⊢
  · exact boundary_injective p he
  · exact apart _ _ he
  · exact apart _ _ he.symm
  simp [center,Fin.ext_iff] at he ⊢
  exact he

variable (H : Clear M p T S R)

def Clear.middle (a : Middle p) (i : ↥R) :=
  (H.half i (center d a)).map expand

theorem Clear.middle_inj (a : Middle p) : Function.Injective (H.middle a) := by
  intro i j he
  have hin : Function.Injective (@expand k (min S (k*(T+1))) Q) := by
    rintro ⟨x,b,t⟩ ⟨y,c,u⟩ h
    cases b <;> cases c <;> simp [expand] at h ⊢ <;> tauto
  have hh := List.map_injective_iff.mpr hin he
  have hl := (sample_length p i.val i.val).trans (sample_length p j.val j.val).symm
  have hu := combine hl (show 1 ≤ center d a by unfold center; omega)
    (by rw [sample_length]; unfold center span; omega) hh
  have hd (z : Name d) : (digits z).drop d = [] := List.drop_eq_nil_of_le (digits_length z).le
  rw [splice ((hd i.val).trans (hd j.val).symm) (u := 0) (by simp) (by omega)
    (by unfold center; omega) (by unfold center; omega)] at hu
  exact Subtype.ext (H.path _ i.property _ j.property j.val hu (H.runs _ j.property).1)

variable [Fintype Q]

def Clear.whole (s : Slot d p) := Sum.elim H.both H.middle s

theorem Clear.whole_inj (s : Slot d p) : Function.Injective (H.whole s) := by
  cases s with
  | inl a => exact H.injective a
  | inr a => exact H.middle_inj a

theorem Clear.all_moves (i : ↥R) :
    ∑ s : Slot d p, (H.whole s i).length ≤ moveStepCount M (sample p i.val i.val) T := by
  have hu := sum_crossingCount_le_moveStepCount M (sample p i.val i.val) T
    (univ.image (place d p))
  rw [sum_image (place_injective d p).injOn,Fintype.sum_sum_type,Fintype.sum_prod_type,sum_comm] at hu
  rw [Fintype.sum_sum_type]
  simpa only [place,whole,Sum.elim_inl,Sum.elim_inr,length,middle,List.length_map,half,
    thin_length] using hu

end Paired

end QGCT.Catalog.Split
