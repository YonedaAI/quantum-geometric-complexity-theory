module

public import QGCT.Masking.QuerySparseProduct

/-!
# Coordinates for phase states and for known XOR masks

The coefficient state has one complex entry for each branch. The
masked embedding is an isometry and the coordinate readout is a
contraction, including away from the phase subspace.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open Noise (combine emptyTable)
open scoped Classical

namespace Coherent.Sparsify

open Cycles (row energy observed)
open Fingerprint
open Coherent.Dense (mask mask_char mask_size Tuples)
open Coherent.Dense.Quadratic (Sparse)

variable {n m l c k t s q D B r : ℕ} {f g u : BooleanFunction n}
    {z : Fin m → BitString n} {δ ε : ℝ}
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def phase (Z : I → Tuples n k) (f : BooleanFunction n) : Coord I :=
  WithLp.toLp 2 fun i => (normal I:ℂ) * character f (mask (Z i))

omit [Fintype I] in
theorem char_norm (w : Tuples n k) (f : BooleanFunction n) :
    ‖character f (mask w)‖^2 = 1 := by
  rw [mask_char,Complex.norm_real,Real.norm_eq_abs,sq_abs,← prod_pow]
  simp [Mixed.sign_sq]

theorem phase_unit [Nonempty I] (Z : I → Tuples n k) (f : BooleanFunction n) :
    ‖phase Z f‖^2 = 1 := by
  simp only [EuclideanSpace.norm_sq_eq,phase,norm_mul,mul_pow,char_norm,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_one,sum_const,card_univ,nsmul_eq_mul,normal_sq]

theorem phase_product (Z : I → Tuples n k) (W : J → Tuples n t) (f : BooleanFunction n) :
    phase (fun ij : I × J => Fin.append (Z ij.1) (W ij.2)) f =
      outer (phase Z f) (phase W f) := by
  have hh : normal (I × J) = normal I * normal J := by
    rw [normal,normal,normal,Fintype.card_prod,Nat.cast_mul,Real.sqrt_mul (by positivity),mul_inv]
  apply PiLp.ext
  rintro ⟨i,j⟩
  simp only [outer,phase,hh,mask_char,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Complex.ofReal_mul]
  ring

def embed (Z : I → Tuples n k) (u : BooleanFunction n) :
    Coord I →ₗ[ℂ] Space n (Bool × I) where
  toFun x := pack fun i => character u (mask (Z i)) • x i • rest n
  map_add' x y := by simp only [PiLp.add_apply,add_smul,smul_add];rfl
  map_smul' a x := by
    simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
    change pack (fun i => character u (mask (Z i)) • a • x i • rest n) =
      pack (fun i => a • character u (mask (Z i)) • x i • rest n)
    exact congrArg pack (funext fun i => smul_comm ..)

theorem embed_norm (Z : I → Tuples n k) (u : BooleanFunction n) (x : Coord I) :
    ‖embed Z u x‖^2 = ‖x‖^2 := by
  change ‖pack (fun i => character u (mask (Z i)) • x i • rest n)‖ ^ 2 = _
  rw [pack_norm,EuclideanSpace.norm_sq_eq]
  simp only [norm_smul,rest_norm,mul_pow,char_norm,mul_one,one_mul]

theorem embed_phase (Z : I → Tuples n k) (u f : BooleanFunction n) :
    embed Z u (phase Z f) = state (fun i => mask (Z i)) (combine u f) := by
  simp only [embed,state,LinearMap.coe_mk,AddHom.coe_mk]
  apply congrArg pack
  funext i
  simp only [phase,mask_char,Free.sign_combine,prod_mul_distrib,Complex.ofReal_mul,smul_smul]
  congr 1
  ring

def readout (n : ℕ) (I : Type) [Fintype I] : Space n (Bool × I) →ₗ[ℂ] Coord I where
  toFun z := WithLp.toLp 2 fun i => inner ℂ (rest n) (fiber z i)
  map_add' z w := by
    have h (i : I) : fiber (z+w) i = fiber z i + fiber w i := rfl
    simp only [h,inner_add_right]
    rfl
  map_smul' c z := by
    have h (i : I) : fiber (c • z) i = c • fiber z i := rfl
    simp only [h,inner_smul_right]
    rfl

theorem readout_norm (z : Space n (Bool × I)) : ‖readout n I z‖^2 ≤ ‖z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← pack_fiber z,pack_norm]
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_inner_le_norm (rest n) (fiber z i)).trans (by rw [rest_norm,one_mul])

theorem readout_state (Z : I → Tuples n k) (f : BooleanFunction n) :
    readout n I (state (fun i => mask (Z i)) f) = phase Z f := by
  apply PiLp.ext
  intro i
  simp only [readout,LinearMap.coe_mk,AddHom.coe_mk,state,fiber_pack,inner_smul_right,
    inner_self_eq_norm_sq_to_K,rest_norm,RCLike.ofReal_one,one_pow,mul_one,phase]

end Coherent.Sparsify

end QGCT.Masking
