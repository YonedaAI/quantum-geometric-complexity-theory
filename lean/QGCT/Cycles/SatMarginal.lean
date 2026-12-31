module

public import QGCT.Cycles.SatPins

/-!
# Marginal identities for signed input weights
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Frame

def cons (b : Bool) (x : BitString n) : BitString (n+1) := Fin.cons b x

@[simp] theorem cons_zero (b : Bool) (x : BitString n) : cons b x 0 = b := rfl

@[simp] theorem tail_cons (b : Bool) (x : BitString n) : tail (cons b x) = x := by
  funext i
  exact Fin.cons_succ (α := fun _ : Fin (n+1) => Bool) b x i

theorem eta (x : BitString (n+1)) : cons (x 0) (tail x) = x :=
  Fin.cons_self_tail x

@[simp] theorem status_prepend (b : Bool) (x : BitString n) :
    status (cons b x) = add b (status x) := by
  rw [status_cons,cons_zero,tail_cons]

theorem split_sum (a : BitString (n+1) → ℤ) :
    ∑ y, a y = ∑ x : BitString n, a (cons true x) + ∑ x : BitString n, a (cons false x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp a,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem fixes_insert (S : Finset (Fin n)) (x y : BitString (n+1)) :
    fixes (insert 0 (shifted S)) x y ↔ x 0 = y 0 ∧ fixes S (tail x) (tail y) := by
  rw [← shifted_iff]
  exact forall_mem_insert _ _ _

def marginal (a : BitString n → ℤ) (S : Finset (Fin n)) (x : BitString n) :=
  ∑ y, if fixes S x y then a y else 0

def vanishes (a : BitString n → ℤ) (d : ℕ) :=
  ∀ S : Finset (Fin n), S.card ≤ d → ∀ x, marginal a S x = 0

def projection (a : BitString (n+1) → ℤ) (x : BitString n) :=
  a (cons true x) + a (cons false x)

def slice (a : BitString (n+1) → ℤ) (x : BitString n) := a (cons true x)

theorem project_marginal (a : BitString (n+1) → ℤ) (S : Finset (Fin n)) (x : BitString n) :
    marginal (projection a) S x = marginal a (shifted S) (cons true x) := by
  rw [marginal,marginal,split_sum,← sum_add_distrib]
  simp only [projection,shifted_iff,tail_cons,ite_add_ite,zero_add]

theorem slice_marginal (a : BitString (n+1) → ℤ) (S : Finset (Fin n)) (x : BitString n) :
    marginal (slice a) S x = marginal a (insert 0 (shifted S)) (cons true x) := by
  rw [marginal,marginal,split_sum]
  simp [slice,fixes_insert]

theorem vanishes_mono {a : BitString n → ℤ} {d e : ℕ} (h : vanishes a d) (he : e ≤ d) :
    vanishes a e := fun S hs => h S (hs.trans he)

theorem vanish_projection {a : BitString (n+1) → ℤ} {d : ℕ} (h : vanishes a d) :
    vanishes (projection a) d := by
  intro S hs x
  rw [project_marginal]
  exact h _ (by rw [shifted_card]; exact hs) _

theorem vanish_slice {a : BitString (n+1) → ℤ} {d : ℕ} (h : vanishes a (d+1)) :
    vanishes (slice a) d := by
  intro S hs x
  rw [slice_marginal]
  apply h
  refine le_trans (card_insert_le ..) ?_
  rw [shifted_card]
  omega

theorem marginal_nil (a : BitString 0 → ℤ) (x : BitString 0) : marginal a ∅ x = a x := by
  unfold marginal
  rw [sum_eq_single_of_mem x (mem_univ x) (fun y _ hy =>
    (hy (Subsingleton.elim y x)).elim)]
  simp [fixes]

end Frame

end PrefixGeometry

end QGCT.Cycles
