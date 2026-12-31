module

public import QGCT.Cycles.SatOrientation

/-!
# All rectangular signed data and its unoriented Gram matrix

The row restriction, the choice of witness in each cell and all row
weights are arbitrary. The output fields can have any characteristic.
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

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

theorem PairData.symm (h : PairData B D) : PairData D B :=
  fun x v w => (h x v w).symm

theorem PairData.trans (h : PairData A B) (g : PairData B D) : PairData A D :=
  fun x v w => (g x v w).trans (h x v w)

variable (K : Type*) [Field K] {I J : Type*}

def phase (b : Bool) : K := if b then -1 else 1

theorem phase_square (b : Bool) : phase K b ^ 2 = 1 := by
  cases b <;> simp [phase]

theorem phase_xor (a b : Bool) : phase K (a ^^ b) = phase K a * phase K b := by
  cases a <;> cases b <;> simp [phase]

def signed (B : Description) (x : I → List Bool) (v : I → J → List Bool) :
    Matrix I J K := .of fun i j => phase K (B.check (x i,v i j))

theorem PairData.diagonal [Fintype I] [DecidableEq I]
    (h : PairData B D) (x : I → List Bool) :
    ∃ d : I → K, (∀ i, d i ^ 2 = 1) ∧
      ∀ v : I → J → List Bool, signed K D x v = Matrix.diagonal d * signed K B x v := by
  obtain ⟨f,_,hf⟩ := (pair_iff B D).mp h
  refine ⟨fun i => phase K (f (x i)),fun i => phase_square K _,fun v => ?_⟩
  ext i j
  simp only [Matrix.diagonal_mul,signed,Matrix.of_apply,hf,phase_xor]
  exact mul_comm _ _

theorem PairData.gram [Fintype I] (h : PairData B D) (x : I → List Bool)
    (v : I → J → List Bool) (a : I → K) :
    (signed K D x v).transpose * Matrix.of (fun i j => a i * signed K D x v i j) =
      (signed K B x v).transpose * Matrix.of (fun i j => a i * signed K B x v i j) := by
  ext j l
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.transpose_apply,signed,Matrix.of_apply]
  have he := congrArg (phase K) (h (x i) (v i j) (v i l))
  simp only [phase_xor] at he
  rw [mul_left_comm,he,mul_left_comm]

theorem PairData.rank_le [Fintype I] [Finite J] (h : PairData B D)
    (x : I → List Bool) (v : I → J → List Bool) :
    (signed K D x v).rank ≤ (signed K B x v).rank := by
  obtain ⟨d,_,hd⟩ := h.diagonal (J := J) K x
  rw [hd]
  apply Matrix.rank_mul_le_right

theorem PairData.rank [Fintype I] [Finite J] (h : PairData B D)
    (x : I → List Bool) (v : I → J → List Bool) :
    (signed K D x v).rank = (signed K B x v).rank :=
  le_antisymm (h.rank_le K x v) (h.symm.rank_le K x v)

theorem PairData.minor [Fintype I] [DecidableEq I] (h : PairData B D)
    (x : I → List Bool) (v : I → I → List Bool) :
    (signed K D x v).det ^ 2 = (signed K B x v).det ^ 2 := by
  obtain ⟨d,hs,hd⟩ := h.diagonal (J := I) K x
  rw [hd,Matrix.det_mul,Matrix.det_diagonal,mul_pow,← Finset.prod_pow]
  simp [hs]

end Orientation

end PrefixGeometry

end QGCT.Cycles
