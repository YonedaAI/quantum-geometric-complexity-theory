module

public import QGCT.Masking.PositionMatch

/-!
# Shared Boolean circuits for the reference table

Evaluate the address polynomial by Horner's rule, compare its bits
with the input address and conjoin with the unhidden polynomial mask.
The two binary extension fields can use unrelated bases.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

namespace Positions

variable {n k m r : ℕ}

theorem synthesis_eq_word {s : Set (BooleanFunction n)}
    (u v : BitString n → BitString r) (hu : ∀ i, (fun x => u x i) ∈ s)
    (hv : ∀ i, (fun x => v x i) ∈ s) :
    Synthesis interpretation s {fun x => decide (u x = v x)} (r*6+1) := by
  let eqb (i : Fin r) (x : BitString n) := !(u x i ^^ v x i)
  have he (i : Fin r) : Synthesis interpretation s {eqb i} 5 :=
    ((Synthesis.of_mem (hu i)).xor (Synthesis.of_mem (hv i))).not
  have hh := Synthesis.forall_mem univ eqb (fun _ => 5) (fun i _ => he i)
  have hb (a b : Bool) : (!(a ^^ b)) = true ↔ a = b := by cases a <;> cases b <;> decide
  simpa [eqb,hb,funext_iff] using hh

def addressFlag (k : ℕ) (A : BitString m → BitString r) : BooleanFunction (Width k m r) :=
  fun x => decide (A (offset k m r x).1 = (offset k m r x).2)

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] (b : BinaryBasis r K)

theorem address_cost (m : ℕ) (z : Fin (k+1) → K) :
    complexity interpretation (single (addressFlag k (address b m z))) ≤
      2 + evalCost r (k+1) + (r*6+1) := by
  let base : Set (BooleanFunction (Width k m r)) := Set.range (fun z : Bool => fun _ => z)
  let s := inputs (Width k m r) ∪ base
  have hcst : Synthesis interpretation (inputs (Width k m r)) base 2 := by
    simpa [base] using Synthesis.family (s := inputs (Width k m r)) (fun z : Bool => fun _ => z)
      (fun _ => 1) (fun z => Synthesis.const z)
  let y (x : BitString (Width k m r)) := encode b (widen r (offset k m r x).1)
  let u (x : BitString (Width k m r)) := evaluate z (y x)
  have hy : wires b y ⊆ s := by
    rintro _ ⟨i,rfl⟩
    simp only [y,coord_encode]
    by_cases hi : i.val < m
    · refine Set.mem_union_left _ ⟨Fin.castAdd r (Fin.natAdd (k*m) ⟨i.val,hi⟩),?_⟩
      funext x
      simp [widen,hi,offset,argumentWord,front]
    exact Set.mem_union_right _ ⟨false,by funext x; simp [widen,hi]⟩
  have hz (j : Fin (k+1)) : wires b (fun _ : BitString (Width k m r) => z j) ⊆ s := by
    rintro _ ⟨i,rfl⟩
    exact Set.mem_union_right _ ⟨coord b i (z j),rfl⟩
  have he : Synthesis interpretation s (wires b u) (evalCost r (k+1)) :=
    synthesis_evaluate b y hy (fun j _ => z j) hz
  let S := inputs (Width k m r) ∪ wires b u
  have hu (i : Fin r) : (fun x => address b m z (offset k m r x).1 i) ∈ S := by
    refine Set.mem_union_right _ ⟨i,?_⟩
    funext x
    have hh := coord_encode b i ((encode b).symm (u x))
    rw [Equiv.apply_symm_apply] at hh
    exact hh
  have hv (i : Fin r) : (fun x => (offset k m r x).2 i) ∈ S :=
    Set.mem_union_left _ ⟨Fin.natAdd (k*m+m) i,rfl⟩
  exact ((hcst.trans he).trans (synthesis_eq_word _ _ hu hv)).complexity_le

def positionCost (k m r : ℕ) : ℕ :=
  2 + evalCost r (k+1) + (r*6+1) + evalCost m k + 1

theorem onGraph_cost [NeZero m] (z : Fin (k+1) → K) :
    complexity interpretation (single (onGraph k (address b m z) (fun _ => false))) ≤
      positionCost k m r := by
  have hc := Boolean.complexity_and_le (addressFlag k (address b m z))
    (pad r (table m k (fun _ => false)))
  exact hc.trans (Nat.add_le_add_right (Nat.add_le_add (address_cost b m z)
    ((complexity_pad _ _).trans (table_easy _))) _)

end Positions

end QGCT.Masking
