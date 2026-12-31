module

public import QGCT.Secret.QualifiedScheme
public import QGCT.Secret.Sperner
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A uniform parity construction from minimal qualified sets

The generating sets are complements of the maximal blocking
sets for the dual predicate. Their local incidence counts
have the same Sperner bound as in the dual construction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


namespace Qualified

variable {M : Set α → Prop} {T : ι → Set α}


def dual (M : Set α → Prop) (S : Set α) := ¬ M Sᶜ

theorem dual_mono (hm : Monotone M) : Monotone (dual M) := by
  intro S T hST hS hT
  exact hS (hm (Set.compl_subset_compl.mpr hST) hT)

def minimal (M : Set α → Prop) (t : Blocks (dual M)) := (blocking (dual M) t)ᶜ

variable [Fintype α]

theorem generates (hm : Monotone M) : Generates M (minimal M) := by
  intro S
  have hh := maximal_cover (dual_mono hm) Sᶜ
  rw [dual,compl_compl,not_not] at hh
  exact hh.trans (exists_congr fun t => by
    rw [minimal,← Set.compl_subset_compl,compl_compl])

theorem incidence (M : Set α → Prop) (i : α) :
    Fintype.card (Slots (minimal M) i) ≤ middle (Fintype.card α - 1) :=
  by
    have hh := middle_bound (fun t : Slots (minimal M) i => others i t.val.val)
      (fun {u v} h => read_incomparable (M:=dual M) (i:=i) (u:=u) (v:=v) h)
    rw [Fintype.card_subtype_compl (p:=fun x => x = i),Fintype.card_subtype_eq] at hh
    exact hh

theorem sperner (hm : Monotone M) (he : ¬ M ∅) :
    Nonempty (Scheme M (middle (Fintype.card α)*(Fintype.card α-1)+1)
      (middle (Fintype.card α-1))) := by
  apply (generates hm).exists_scheme he _ (incidence M)
  apply Nat.add_le_add_right
  apply (sum_le_sum (fun t _ => Nat.sub_le_sub_right
    (card_le_univ (minimal M t).toFinset) 1)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (blocks_bound _)

end Qualified

end QGCT.Secret