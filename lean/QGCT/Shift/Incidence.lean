module

public import QGCT.Shift.Energy

/-!
# The Hermitian nearest-neighbor verifier

There are two outgoing and two incoming edges. The only entry
depending on the Boolean verifier is the diagonal mark at the row.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Shift

open Matrix
open scoped ComplexOrder

variable {m : ℕ}

def pull (e : Edge m ≃ Edge m) : Matrix (Edge m) (Cell m) ℂ :=
  Matrix.of fun j x => if (e j).1 = x then 1 else 0

theorem pull_apply (e : Edge m ≃ Edge m) (v : Cell m → ℂ) (j : Edge m) :
    (pull e *ᵥ v) j = v (e j).1 := by
  simp [mulVec,dotProduct,pull,ite_mul]

theorem adjoint_pull (e : Edge m ≃ Edge m) (u : Edge m → ℂ) (x : Cell m) :
    ((pull e)ᴴ *ᵥ u) x = ∑ b, u (e.symm (x,b)) := by
  change ∑ j, ((pull e)ᴴ x j * u j) = _
  rw [← e.symm.sum_comp (fun j => (pull e)ᴴ x j * u j),Fintype.sum_prod_type]
  simp [pull,ite_mul,apply_ite]

def gradient (m : ℕ) := pull (edgeEquiv m) - pull (Equiv.refl (Edge m))

theorem diff (v : Cell m → ℂ) (e : Edge m) :
    (gradient m *ᵥ v) e = v (step e).1 - v e.1 := by
  rw [gradient,sub_mulVec,Pi.sub_apply,pull_apply,pull_apply]
  rfl

def penalty (f : Cell m → Bool) : Matrix (Cell m) (Cell m) ℂ :=
  Matrix.diagonal fun x => if f x then 1 else 0

def H (f : Cell m → Bool) := (gradient m)ᴴ * gradient m + penalty f

theorem positive (f : Cell m → Bool) : (H f).PosSemidef := by
  apply (posSemidef_conjTranspose_mul_self _).add
  apply PosSemidef.diagonal
  intro x
  change (0:ℂ) ≤ if f x then 1 else 0
  split <;> simp

theorem penalty_apply (f : Cell m → Bool) (v : Cell m → ℂ) (x : Cell m) :
    (penalty f *ᵥ v) x = if f x then v x else 0 := by
  simp [penalty,mulVec_diagonal,ite_mul]

theorem local_action (f : Cell m → Bool) (v : Cell m → ℂ) (x : Cell m) :
    (H f *ᵥ v) x =
      ((∑ b : Bool, (v x - v (reverseStep (x,b)).1)) -
        (∑ b : Bool, (v (push x b) - v x))) + if f x then v x else 0 := by
  have hr (b : Bool) : (step (reverseStep (x,b))).1 = x := by
    rw [← edge_inverse]
    exact congrArg Prod.fst ((edgeEquiv m).apply_symm_apply (x,b))
  have hd (u : Edge m → ℂ) : ((gradient m)ᴴ *ᵥ u) x =
      (∑ b : Bool, u (reverseStep (x,b))) - ∑ b : Bool, u (x,b) := by
    rw [gradient,conjTranspose_sub,sub_mulVec,Pi.sub_apply,adjoint_pull,adjoint_pull]
    simp [edge_inverse]
  rw [H,add_mulVec,Pi.add_apply,penalty_apply,← mulVec_mulVec,hd]
  simp only [diff,hr]
  rfl

def loss (f : Cell m → Bool) (v : Cell m → ℂ) :=
  ∑ x, if f x then ‖v x‖^2 else 0

def form (f : Cell m → Bool) (v : Cell m → ℂ) := energy v + loss f v

theorem conj_product (z : ℂ) : star z * z = (↑(‖z‖^2) : ℂ) := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem quadratic (f : Cell m → Bool) (v : Cell m → ℂ) :
    star v ⬝ᵥ (H f *ᵥ v) = (form f v : ℂ) := by
  rw [H,add_mulVec,dotProduct_add,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,
    form,energy,loss,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_sum]
  congr 1
  · exact sum_congr rfl fun e _ => by
      rw [Pi.star_apply,conj_product,diff]
      rfl
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply,penalty_apply]
  cases f x
  · simp
  exact conj_product _

end QGCT.Shift
