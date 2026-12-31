module

public import QGCT.Masking.BinaryField
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis

/-!
# Boolean synthesis of a binary field multiplication and addition

All basis structure constants are fixed bits. Each of the `m` output
coordinates needs at most `m²` conjunctions, a finite XOR, and one
more XOR with the addend. Inputs and earlier results are shared.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {s : Set (BooleanFunction n)}

theorem synthesis_bit_sum {ι : Type*} (S : Finset ι) (F : ι → BitString n → ZMod 2)
    (hf : ∀ i, Synthesis interpretation s {fun x => bit.symm (F i x)} 1) :
    Synthesis interpretation s {fun x => bit.symm (∑ i ∈ S, F i x)} (S.card * 5 + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Synthesis.const (s := s) false
  | @insert i S hi ih =>
    simp only [sum_insert hi, bit_add, card_insert_of_notMem hi]
    exact ((hf i).xor ih).mono .rfl .rfl (by omega)

variable (b : BinaryBasis m K)

/-- Multiplication in the coordinates of the chosen binary basis. -/
theorem repr_product (x y : K) (r : Fin m) :
    b.repr (x * y) r = ∑ p : Fin m × Fin m,
      b.repr x p.1 * b.repr y p.2 * b.repr (b p.1 * b p.2) r := by
  have he : x * y = ∑ p : Fin m × Fin m,
      (b.repr x p.1 * b.repr y p.2) • (b p.1 * b p.2) := by
    calc
      _ = (∑ i, b.repr x i • b i) * (∑ j, b.repr y j • b j) := by rw [b.sum_repr,b.sum_repr]
      _ = _ := by
        rw [Fintype.sum_prod_type, sum_mul]
        simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (b.repr y _) (b.repr x _)]
  rw [he]
  change b.equivFun _ r = _
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    Module.Basis.equivFun_apply]

/-- Set of bit-valued wires encoding a field word. -/
def wires (u : BitString n → K) : Set (BooleanFunction n) :=
  Set.range fun i x => coord b i (u x)

theorem synthesis_coord {u : BitString n → K} (hu : wires b u ⊆ s) (r : Fin m) :
    Synthesis interpretation s {fun x => coord b r (u x)} 0 :=
  Synthesis.of_mem (hu ⟨r,rfl⟩)

theorem synthesis_coord_product {u v : BitString n → K}
    (hu : wires b u ⊆ s) (hv : wires b v ⊆ s) (r : Fin m) :
    Synthesis interpretation s {fun x => coord b r (u x * v x)} (m*m*5 + 1) := by
  let F (p : Fin m × Fin m) (x : BitString n) :=
    b.repr (u x) p.1 * b.repr (v x) p.2 * b.repr (b p.1 * b p.2) r
  have hf (p : Fin m × Fin m) :
      Synthesis interpretation s {fun x => bit.symm (F p x)} 1 := by
    simp only [F,bit_mul]
    cases hx : bit.symm (b.repr (b p.1 * b p.2) r)
    · simp only [Bool.and_false]
      exact Synthesis.const false
    · simp only [Bool.and_true]
      exact (synthesis_coord b hu p.1).and (synthesis_coord b hv p.2)
  have hh := synthesis_bit_sum univ F hf
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at hh
  have he : (fun x => coord b r (u x * v x)) =
      fun x => bit.symm (∑ p, F p x) := by
    funext x
    rw [coord, repr_product]
  rwa [he]

/-- Gate budget for one simultaneous field multiply-add. -/
def stepCost (m : ℕ) : ℕ := m * (m*m*5 + 5)

theorem synthesis_mul_add {u v w : BitString n → K}
    (hu : wires b u ⊆ s) (hv : wires b v ⊆ s) (hw : wires b w ⊆ s) :
    Synthesis interpretation s (wires b (fun x => u x * v x + w x)) (stepCost m) := by
  have hh (r : Fin m) :
      Synthesis interpretation s {fun x => coord b r (u x * v x + w x)} (m*m*5 + 5) := by
    simp only [coord_add]
    exact (synthesis_coord_product b hu hv r).xor (synthesis_coord b hw r)
  simpa only [wires,stepCost,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    Synthesis.family (fun r x => coord b r (u x * v x + w x)) (fun _ => m*m*5 + 5) hh

end QGCT.Masking
