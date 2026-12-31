module

public import QGCT.Restrictions.Union

/-!
# A first payment is a monotone submodular reading of at most k inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

def points (a : Sample n r k) : Finset (BitString n) :=
  univ.image (fun j => X a.1 (a.2 j))

theorem width (a : Sample n r k) : (points a).card ≤ k :=
  card_image_le.trans (by rw [card_univ,Fintype.card_fin])

theorem local_test (a : Sample n r k) {f g : BooleanFunction n}
    (h : ∀ y ∈ points a, f y = g y) : ordinary a f ↔ ordinary a g := by
  unfold ordinary fits agrees
  have hh (j) : f (X a.1 (a.2 j)) = g (X a.1 (a.2 j)) :=
    h _ (mem_image_of_mem _ (mem_univ j))
  simp only [hh]

theorem escaped_add (a : Sample n r k) (S : Pool n) (f : BooleanFunction n) :
    Escaped a (insert f S) ↔ ¬ordinary a f ∨ Escaped a S := by simp [Escaped]

theorem escaped_mono (a : Sample n r k) {S T : Pool n} (h : S ⊆ T) :
    Escaped a S → Escaped a T := by
  rintro ⟨f,hf,he⟩
  exact ⟨f,h hf,he⟩

def row (a : Sample n r k) (w : ℝ) (hw : 0 ≤ w) : Row n where
  points := points a
  value S := if Escaped a S then w else 0
  mono := by
    intro S T h
    dsimp only
    by_cases hh : Escaped a S
    · simp [hh,escaped_mono a h hh]
    simp [hh]
    split <;> first | exact hw | exact le_rfl
  agree S f g h := by simp only [escaped_add,local_test a h]

theorem charge_row (a : Sample n r k) (w : ℝ) (hw : 0 ≤ w)
    (S : Pool n) (f : BooleanFunction n) :
    (row a w hw).charge S f = if fresh a S f then w else 0 := by
  simp only [Row.charge,row,escaped_add,fresh]
  by_cases hs : Escaped a S <;> by_cases hf : ordinary a f <;> simp [hf,hs]

theorem submodular (a : Sample n r k) (w : ℝ) (hw : 0 ≤ w) (S T : Pool n) :
    (row a w hw).value (S ∪ T) + (row a w hw).value (S ∩ T) ≤
      (row a w hw).value S + (row a w hw).value T := by
  have hu : Escaped a (S ∪ T) ↔ Escaped a S ∨ Escaped a T := by
    simp only [Escaped,Set.mem_union]
    grind
  have hl := escaped_mono a (show S ∩ T ⊆ S from Set.inter_subset_left)
  have hr := escaped_mono a (show S ∩ T ⊆ T from Set.inter_subset_right)
  simp only [row,hu]
  split_ifs <;> grind

end QGCT.Restrictions
