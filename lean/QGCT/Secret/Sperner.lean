module

public import QGCT.Secret.Maximal
public import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Uniform source and local widths via Sperner's theorem

The global family is an antichain on m points. The subfamily
read by a given participant is an antichain on m−1 points.
The two bounds apply simultaneously in the same scheme.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


def middle (m : ℕ) := m.choose (m/2)

theorem middle_bound [Fintype α] [Fintype ι] (B : ι → Set α)
    (h : ∀ {u v}, B u ⊆ B v → u = v) : Fintype.card ι ≤ middle (Fintype.card α) := by
  let y : ι → Finset α := fun i => (B i).toFinset
  have hi : Function.Injective y := by
    intro u v he
    exact h (Set.toFinset_subset_toFinset.mp he.le)
  let A := univ.image y
  have ha : IsAntichain (· ⊆ ·) (SetLike.coe A) := by
    intro s hs t ht hn hst
    obtain ⟨u,_,rfl⟩ := mem_image.mp hs
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    exact hn (congrArg y (h (Set.toFinset_subset_toFinset.mp hst)))
  have hh := ha.sperner
  unfold A at hh
  rw [card_image_of_injective _ hi,card_univ] at hh
  exact hh

variable [Fintype α] {M : Set α → Prop}

theorem blocks_bound (M : Set α → Prop) :
    Fintype.card (Blocks M) ≤ middle (Fintype.card α) :=
  middle_bound (blocking M) incomparable

theorem reads_bound (M : Set α → Prop) (i : α) :
    Fintype.card (Cover.Reads (blocking M) i) ≤ middle (Fintype.card α - 1) := by
  have hh := middle_bound (fun t : Cover.Reads (blocking M) i => others i t.val.val)
    read_incomparable
  rw [Fintype.card_subtype_compl (p:=fun x => x = i),Fintype.card_subtype_eq] at hh
  exact hh

theorem sperner (hm : Monotone M) (he : ¬ M ∅) :
    Nonempty (Scheme M (middle (Fintype.card α)) (middle (Fintype.card α-1))) :=
  (maximal_cover hm).exists_scheme he (blocks_bound M) (reads_bound M)

end QGCT.Secret