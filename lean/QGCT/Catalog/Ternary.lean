module

public import QGCT.Catalog.Sharp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A uniform bound on small-request families

Each subset of size at most 5/16 of a finite population can be marked in
one color and its complement colored in two further colors. Counting
ternary strings gives a loss of at least one bit per sixteen positions.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Tail

def Small (X : Type*) [Fintype X] (k : ℕ) := {S : Set X | S.ncard ≤ k}

variable {X : Type*} [Fintype X] {n : ℕ}

def color (U : Σ S : Small X k, ↥(S.valᶜ) → Bool) : X → Option Bool :=
  fun x => if h : x ∈ U.1.val then none else some (U.2 ⟨x,h⟩)

theorem color_injective : Function.Injective (color (X := X) (k := k)) := by
  rintro ⟨S,f⟩ ⟨T,g⟩ he
  have hu : S = T := by
    apply Subtype.ext
    ext x
    have hx := congrFun he x
    by_cases hs : x ∈ S.val <;> by_cases ht : x ∈ T.val <;> simp [color,hs,ht] at hx ⊢
  subst T
  have hf : f = g := by
    funext x
    have hn : x.val ∉ S.val := x.property
    simpa [color,hn] using congrFun he x.val
  rw [hf]

theorem small_count (h : Fintype.card X = 16*n) :
    Fintype.card (Small X (5*n)) ≤ 2^(15*n) := by
  have hu := Fintype.card_le_of_injective _ (color_injective (X := X) (k := 5*n))
  rw [Fintype.card_sigma,Fintype.card_fun,Fintype.card_option,Fintype.card_bool,h] at hu
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(11*n) from Nat.pow_pos (by decide))
  calc
    _ = ∑ _ : Small X (5*n), 2^(11*n) := by simp
    _ ≤ ∑ S : Small X (5*n), Fintype.card (↥(S.valᶜ) → Bool) := by
      apply Finset.sum_le_sum
      intro S _
      rw [Fintype.card_fun,Fintype.card_bool,← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq,Set.ncard_compl,Nat.card_eq_fintype_card,h]
      have hs : S.val.ncard ≤ 5*n := S.property
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 3^(16*n) := hu
    _ ≤ _ := by
      rw [← Nat.pow_add,show 15*n+11*n = 26*n by omega,Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _

/-- One sixteenth of the number of Boolean functions, in the range used below. -/
def block (m : ℕ) := 2^(2^m-4)

theorem blocks (hm : 14 ≤ m) : 2^(2^m) = 16 * block m := by
  have := Nat.lt_two_pow_self (n := m)
  unfold block
  rw [show 16 = 2^4 by decide, ← Nat.pow_add,Nat.add_sub_of_le (by omega)]

theorem margin (hm : 14 ≤ m) : 4096 * 2^m ≤ block m := by
  have h : m+16 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      rw [Nat.pow_succ]
      omega
  unfold block
  rw [show 4096 = 2^12 by decide,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem below_width (hm : 14 ≤ m) {R : ℕ} (hr : 2^(2^m)-m ≤ R) :
    15 * block m < menuWidth m R := by
  have hw := global_log hm hr
  have := blocks hm
  have := margin hm
  have := Nat.lt_two_pow_self (n := m)
  omega

theorem low_count (hm : 14 ≤ m) :
    Fintype.card (Small (BooleanFunction m) (5 * block m)) ≤ 2 ^ (15 * block m) :=
  small_count (Nat.card_eq_fintype_card.symm.trans ((function_count m).trans (blocks hm)))

end Tail

end QGCT.Catalog
