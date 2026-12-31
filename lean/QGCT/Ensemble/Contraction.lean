module

public import QGCT.Ensemble.Endpoints

/-!
# Quadratic contraction in operator norm
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing

variable {A B C D : Spin}

theorem unit (ha : Aᴴ * A = 1) : A ∈ unitary Spin := ⟨ha,other ha⟩

theorem adj_unit (ha : Aᴴ * A = 1) : Aᴴ ∈ unitary Spin :=
  unit (by rw [conjTranspose_conjTranspose,other ha])

theorem multiplication (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1) (B C : Spin) :
    ‖A*B-C*D‖ ≤ ‖B-D‖ + ‖A-C‖ := by
  rw [show A*B-C*D = A*(B-D)+(A-C)*D by rw [mul_sub,sub_mul]; abel]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mem_unitary_mul _ (unit ha),
    norm_mul_mem_unitary _ (unit hd)])

theorem comm_norm (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    ‖bracket A B - 1‖ = ‖A*B-B*A‖ := by
  have h : B*A*Aᴴ*Bᴴ = 1 := by rw [Matrix.mul_assoc B A,other ha,mul_one,other hb]
  rw [bracket,← h,← sub_mul,← sub_mul,norm_mul_mem_unitary _ (adj_unit hb),
    norm_mul_mem_unitary _ (adj_unit ha)]

theorem contract (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    ‖bracket A B - 1‖ ≤ 2*‖A-1‖*‖B-1‖ := by
  rw [comm_norm ha hb,
    show A*B-B*A = (A-1)*(B-1)-(B-1)*(A-1) by
      simp only [mul_sub,sub_mul,mul_one,one_mul]; abel]
  exact (norm_sub_le _ _).trans
    ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))

theorem initial_shrink (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    ‖bracket A B - 1‖ ≤ 2*‖A-1‖ := by
  rw [comm_norm ha hb,
    show A*B-B*A = (A-1)*B-B*(A-1) by rw [sub_mul,mul_sub,one_mul,mul_one]; abel]
  exact (norm_sub_le _ _).trans_eq (by
    rw [norm_mul_mem_unitary _ (unit hb),norm_mem_unitary_mul _ (unit hb),two_mul])

theorem preserve (ha : Aᴴ * A = 1) (B : Spin) :
    ‖A*B*Aᴴ-1‖ = ‖B-1‖ := by
  rw [show A*B*Aᴴ-1 = A*(B-1)*Aᴴ by rw [mul_sub,mul_one,sub_mul,other ha],
    norm_mul_mem_unitary _ (adj_unit ha),norm_mem_unitary_mul _ (unit ha)]

end QGCT.Ensemble
