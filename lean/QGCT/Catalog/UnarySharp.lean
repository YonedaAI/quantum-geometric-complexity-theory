module

public import QGCT.Catalog.UnaryCode
public import QGCT.Catalog.UnaryProfiles
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A leading constant of six without the input-neutrality condition

For every representative of cost greater than four, all twelve labels
give genuine discrepancies and determine their representative. The
number of exceptions to this exact count has a polynomial bound in
the number of input bits.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

open Sparse

/-- Normalized truth tables outside the four-gate class. -/
abbrev Large (m : ℕ) := {g : Ground m // ¬complexity interpretation (single g.val) ≤ 4}

theorem sign_hard (g : Large m) (b : Bool) :
    3 < complexity interpretation (single (sign g.val b)) := by
  have h := not_le.mp g.property
  cases b
  · rw [sign_false]
    omega
  have he := one_member (f := neg g.val.val) (g := g.val.val)
    (show g.val.val ∈ cone (neg g.val.val) from ⟨Bool.not,neg_neg _⟩)
  rw [sign_true]
  omega

theorem sign_variable (g : Large m) (b : Bool) : ¬ Constant (sign g.val b) := by
  rintro ⟨c,h⟩
  have hh := sign_hard g b
  rw [h] at hh
  have := constant_cost (m := m) c
  omega

theorem sign_eq {g h : Ground m} {a b : Bool} (he : sign g a = sign h b) :
    g = h ∧ a = b :=
  ⟨(normalize_sign _ _).symm.trans ((congrArg normalize he).trans (normalize_sign _ _)),
    (sign_base _ _).symm.trans ((congrFun he _).trans (sign_base _ _))⟩

theorem draw_forced (g : Large m) (U : Flags) (C : Set Bool) :
    draw g.val U C ∈ forced m := by
  have hs := draw_simple g.val U C
  obtain ⟨b,hb⟩ := flags_nonempty U
  have hh := height_ge (show sign g.val b ∈ draw g.val U C from Or.inl ⟨b,hb,rfl⟩)
  exact ⟨hs,lt_of_le_of_lt (by have := hs.size; omega) ((sign_hard g b).trans_le hh)⟩

theorem sign_read (g : Large m) (h : Ground m) (b : Bool) (U : Flags) (C : Set Bool) :
    sign g.val b ∈ draw h U C ↔ h = g.val ∧ b ∈ U.val := by
  constructor
  · rintro (⟨a,ha,he⟩|⟨c,_,he⟩)
    · obtain ⟨hg,hab⟩ := sign_eq he
      exact ⟨hg,hab ▸ ha⟩
    exact (sign_variable g b ⟨c,he.symm⟩).elim
  rintro ⟨rfl,hb⟩
  exact Or.inl ⟨b,hb,rfl⟩

theorem const_read (g : Large m) (b : Bool) (U : Flags) (C : Set Bool) :
    (fun _ => b) ∈ draw g.val U C ↔ b ∈ C := by
  constructor
  · rintro (⟨a,_,he⟩|⟨a,ha,he⟩)
    · exact (sign_variable g a ⟨b,he⟩).elim
    have hb : a = b := congrFun he (fun _ => false)
    exact hb ▸ ha
  exact fun h => Or.inr ⟨b,h,rfl⟩

theorem draw_bound (m : ℕ) : Fintype.card (Large m) * 12 ≤ Fintype.card (forced m) := by
  let E (x : Large m × Flags × Set Bool) : forced m :=
    ⟨_,draw_forced x.1 x.2.1 x.2.2⟩
  have he : Function.Injective E := by
    rintro ⟨g,U,C⟩ ⟨h,V,D⟩ hx
    have hu : draw g.val U C = draw h.val V D := congrArg Subtype.val hx
    obtain ⟨b,hb⟩ := flags_nonempty U
    have he : sign g.val b ∈ draw h.val V D := hu ▸ (show sign g.val b ∈ draw g.val U C from
      Or.inl ⟨b,hb,rfl⟩)
    have heq : h = g := Subtype.ext ((sign_read g _ _ _ _).mp he).1
    subst h
    have hv : U = V := by
      apply Subtype.ext
      ext a
      simpa only [sign_read g, true_and] using
        (show sign g.val a ∈ draw g.val U C ↔ sign g.val a ∈ draw g.val V D by rw [hu])
    have hd : C = D := by
      ext a
      rw [← const_read g a U C,← const_read g a V D,hu]
    rw [hv,hd]
  have hc := Fintype.card_le_of_injective E he
  rw [Fintype.card_prod,Fintype.card_prod,flags_card,Fintype.card_set,Fintype.card_bool] at hc
  exact hc

theorem cheap_cost (m r : ℕ) :
    Fintype.card (Easy m r) ≤ (4 * letters m r)^r * (m+r) := by
  let D := Σ P : Peak m r, P.val
  have hs (f : Easy m r) : ∃ u : D, u.2.val = f.val := by
    obtain ⟨P,hP⟩ := (peaks_exact m r {f.val}).mp
      ((optimalPrice_singleton _).le.trans f.property)
    exact ⟨⟨P,⟨_,Set.singleton_subset_iff.mp hP⟩⟩,rfl⟩
  choose U hU using hs
  have hi : Function.Injective U := by
    intro f g h
    exact Subtype.ext ((hU f).symm.trans ((congrArg (fun d : D => d.2.val) h).trans (hU g)))
  apply (Fintype.card_le_of_injective U hi).trans
  unfold D
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Peak m r, (m+r) := by
      apply Finset.sum_le_sum
      intro P _
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,P.card]
      exact min_le_left _ _
    _ = Fintype.card (Peak m r) * (m+r) := by simp
    _ ≤ _ := by
      have hr : 1 ≤ r^r := by cases r with
        | zero => decide
        | succ => exact Nat.pow_pos (Nat.succ_pos _)
      exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ hr).trans (width_pow_le _ _))

theorem missing (m : ℕ) :
    Fintype.card (Ground m) ≤ Fintype.card (Large m) + (4 * letters m 4)^4 * (m+4) := by
  let X := {g : Ground m // complexity interpretation (single g.val) ≤ 4}
  let F (g : X) : Easy m 4 := ⟨g.val.val,g.property⟩
  have he : Function.Injective F := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun u : Easy m 4 => u.val) h))
  have hc := (Fintype.card_le_of_injective F he).trans (cheap_cost _ _)
  unfold X at hc
  unfold Large
  rw [Fintype.card_subtype_compl]
  omega

/-- A completely explicit polynomial error for the optimal discrepancy count. -/
theorem six (m : ℕ) : Fintype.card (forced m) ≤ 6 * 2^(2^m) ∧
    6 * 2^(2^m) ≤ Fintype.card (forced m) + 12 * ((4 * letters m 4)^4 * (m+4)) := by
  refine ⟨six_upper m,?_⟩
  have := ground_card m
  have := draw_bound m
  have := missing m
  omega

end Unary

end QGCT.Catalog
