module

public import QGCT.Generation.Table

/-!
# The two orbit matrices of a state

A cyclic vector of a unitary abelian action on the regular dimension
is also cyclic for the dual action. Its two orbit matrices allow us to
read, and to synthesize, all two-sided coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

open QGCT.Marked
open scoped ComplexOrder

variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq W] (S : G → Matrix W W ℂ) (v : W → ℂ)

def columns : Matrix W G ℂ := .of fun w i => (S i *ᵥ v) w

def rows : Matrix G W ℂ := .of fun j w => (star v ᵥ* S j) w

omit [DecidableEq G] [DecidableEq W] [Fintype G] in
theorem dual (hu : ∀ g, (S g)ᴴ = S (-g)) :
    rows S v = reindex (Equiv.neg G) (Equiv.refl W) (columns S v)ᴴ := by
  ext i j
  change (star v ᵥ* S i) j = star (S (-i) *ᵥ v) j
  rw [star_mulVec,hu,neg_neg]

omit [DecidableEq G] [DecidableEq W] in
theorem dual_rank (hu : ∀ g, (S g)ᴴ = S (-g)) :
    (rows S v).rank = (columns S v).rank := by
  rw [dual S v hu,rank_reindex,rank_conjTranspose]

omit [DecidableEq W] [AddCommGroup G] in
theorem factor (i j : G) :
    S i * pin v * S j = columns S v * Matrix.single i j (1 : ℂ) * rows S v := by
  rw [pin,mul_vecMulVec,vecMulVec_mul]
  ext a b
  rw [vecMulVec_apply,Matrix.mul_apply,sum_eq_single_of_mem j (mem_univ _),
    mul_single_apply_same,mul_one]
  · rfl
  intro k _ hk
  rw [mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem inverse (X : Matrix ι κ ℂ) (hc : Fintype.card ι = Fintype.card κ)
    (hx : X.rank = Fintype.card ι) :
    ∃ Y : Matrix κ ι ℂ, X * Y = 1 ∧ Y * X = 1 := by
  obtain ⟨Y,hy⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hx)
  exact ⟨Y,hy,(mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mp hy⟩

def extract (X : Matrix κ ι ℂ) (Y : Matrix ι κ ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun A := X * A * Y
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem restore (A : Matrix ι ι ℂ) (X : Matrix ι κ ℂ) (Y : Matrix κ ι ℂ)
    (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) (hl : X * L = 1) (hr : R * Y = 1) :
    A = ∑ i, ∑ j, extract L R A i j • (X * Matrix.single i j (1 : ℂ) * Y) := by
  calc
    A = X * extract L R A * Y := by
      change A = X * (L * A * R) * Y
      rw [← Matrix.mul_assoc X,← Matrix.mul_assoc X,hl,one_mul,Matrix.mul_assoc,hr,mul_one]
    _ = _ := by
      conv_lhs => rw [matrix_eq_sum_single (extract L R A)]
      simp only [Matrix.mul_sum,Matrix.sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← Matrix.smul_mul,← Matrix.mul_smul,Matrix.smul_single,smul_eq_mul,mul_one]

end QGCT.Generation
