module

public import QGCT.Masking.PolynomialMask
public import QGCT.Masking.FieldCircuit
public import CslibFrontier.Computability.Circuit.Synthesis

/-!
# Shared circuits for polynomial masks

Horner evaluation uses a single multiply-add per coefficient. The
circuit constructs all coordinates of each partial value together.
For the reverse direction one constant gate suffices to restrict all
coefficient bits to zero.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n m k : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] (b : BinaryBasis m K)

/-- The full cost bound for evaluation by Horner's rule. -/
def evalCost (m k : ℕ) := 1 + k * stepCost m

theorem synthesis_evaluate {s : Set (BooleanFunction n)} (y : BitString n → K)
    (hy : wires b y ⊆ s) (z : Fin k → BitString n → K) (hz : ∀ i, wires b (z i) ⊆ s) :
    Synthesis interpretation s (wires b (fun x => evaluate (fun j => z j x) (y x)))
      (evalCost m k) := by
  induction k with
  | zero =>
    apply (Synthesis.const (s := s) false).mono .rfl _ (by simp [evalCost])
    rintro _ ⟨i,rfl⟩
    simp [evaluate]
  | succ k ih =>
    let u (x : BitString n) := evaluate (fun j : Fin k => z j.succ x) (y x)
    have hu : Synthesis interpretation s (wires b u) (evalCost m k) :=
      ih (fun j => z j.succ) (fun j => hz j.succ)
    have hh := hu.trans (synthesis_mul_add b (u := u) Set.subset_union_right
      (hy.trans Set.subset_union_left) ((hz 0).trans Set.subset_union_left))
    have he : (fun x => evaluate (fun j => z j x) (y x)) =
        fun x => u x * y x + z 0 x := by
      funext x
      rw [evaluate_succ]
      rfl
    rw [he,show evalCost m (k+1) = evalCost m k + stepCost m by
      simp only [evalCost, Nat.succ_mul, Nat.add_assoc]]
    exact hh

/-- Simultaneously construct every coordinate bit of the polynomial
value from the ordinary input wires. -/
theorem synthesis_evaluationBits (k : ℕ) :
    Synthesis interpretation (inputs (k*m+m))
      (Set.range fun r => evaluationBit b r k) (evalCost m k) := by
  let y (x : BitString (k*m+m)) := encode b (argumentWord k m x)
  let z (j : Fin k) (x : BitString (k*m+m)) := coefficients b k x j
  have hy : wires b y ⊆ inputs (k*m+m) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.natAdd (k*m) i,funext fun x => (coord_encode b i (argumentWord k m x)).symm⟩
  have hz (j : Fin k) : wires b (z j) ⊆ inputs (k*m+m) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castAdd m (finProdFinEquiv (j,i)),
      funext fun x => (coord_encode b i (coefficientWords k m x j)).symm⟩
  exact synthesis_evaluate b y hy z hz

theorem complexity_evaluationBit (r : Fin m) (k : ℕ) :
    complexity interpretation (single (evaluationBit b r k)) ≤ evalCost m k :=
  ((synthesis_evaluationBits b k).mono .rfl
    (Set.singleton_subset_iff.mpr ⟨r,rfl⟩) le_rfl).complexity_le

theorem complexity_masked_le (r : Fin m) (k : ℕ) (f : BooleanFunction m) :
    complexity interpretation (single (masked b r k f)) ≤
      evalCost m k + complexity interpretation (single f) + 4 := by
  obtain ⟨c,hc,hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  have ht : Synthesis interpretation (inputs (k*m+m))
      {fun x => f (argumentWord k m x)} c.size := by
    let z (i : Fin m) (x : BitString (k*m+m)) := argumentWord k m x i
    have hz (i : Fin m) : z i ∈ inputs (k*m+m) := ⟨Fin.natAdd (k*m) i,rfl⟩
    apply (Synthesis.circuit (I := interpretation) c z hz).mono .rfl _ le_rfl
    exact Set.singleton_subset_iff.mpr ⟨0,funext fun x => congrFun (hc (argumentWord k m x)) 0⟩
  have he : Synthesis interpretation (inputs (k*m+m)) {evaluationBit b r k} (evalCost m k) :=
    (synthesis_evaluationBits b k).mono .rfl (Set.singleton_subset_iff.mpr ⟨r,rfl⟩) le_rfl
  rw [← hs]
  exact (he.xor ht).complexity_le

/-- The restriction bound holds for every circuit computing the masked
predicate, with no requirement that it use polynomial evaluation. -/
theorem complexity_le_masked_add_one (r : Fin m) (k : ℕ) (f : BooleanFunction m) :
    complexity interpretation (single f) ≤
      complexity interpretation (single (masked b r k f)) + 1 := by
  obtain ⟨c,hc,hs⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single (masked b r k f))
  let g (i : Fin (k*m+m)) (x : BitString m) := Fin.append (fun _ : Fin (k*m) => false) x i
  have hg (i : Fin (k*m+m)) : g i ∈ inputs m ∪ ({fun _ => false} : Set (BooleanFunction m)) := by
    cases i using Fin.addCases with
    | left j => exact Set.mem_union_right _ (funext fun x => Fin.append_left _ _ _)
    | right j => exact Set.mem_union_left _ ⟨j,funext fun x => (Fin.append_right _ _ _).symm⟩
  have ht : {f} ⊆ Set.range (fun j x => c.eval interpretation (fun i => g i x) j) := by
    refine Set.singleton_subset_iff.mpr ⟨0,funext fun x => ?_⟩
    change c.eval interpretation (Fin.append (fun _ : Fin (k*m) => false) x) 0 = f x
    rw [hc,single_apply,masked_zero]
  have he := (Synthesis.const (s := inputs m) false).trans
    ((Synthesis.circuit (I := interpretation) c g hg).mono .rfl ht le_rfl)
  simpa only [hs,Nat.add_comm] using he.complexity_le

end QGCT.Masking
