module

public import QGCT.Quantum.SatCorrelationDegree

/-!
# Degree of state amplitudes and arbitrary linear maps
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open scoped Classical BigOperators ComplexConjugate

variable {n L k m j T : ℕ} {I : Type} {θ : BitString n → I}
    {f g w : BitString n → ℂ}
variable {J : Type*} [Fintype J] {V U : BitString n → EuclideanSpace ℂ J}
    {F : BitString n → Module.End ℂ (EuclideanSpace ℂ J)}

/-- Every coordinate amplitude has the indicated relative degree. -/
def States (θ : BitString n → I) (k : ℕ) (V : BitString n → EuclideanSpace ℂ J) :=
  ∀ i, Degree θ k (fun x => V x i)

/-- The image of each fixed vector has the indicated relative degree.
Equivalently one may test the columns of the operator matrix. -/
def Operators (θ : BitString n → I) (k : ℕ)
    (F : BitString n → Module.End ℂ (EuclideanSpace ℂ J)) :=
  ∀ v, States θ k (fun x => F x v)

omit [Fintype J] in
lemma states_public (h : ∀ x y, θ x = θ y → V x = V y) : States θ k V :=
  fun i => Degree.public_value (fun x y e => by rw [h x y e])

omit [Fintype J] in
lemma operators_public (h : ∀ x y, θ x = θ y → F x = F y) : Operators θ k F :=
  fun v => states_public (fun x y e => by rw [h x y e])

lemma columns (L : Module.End ℂ (EuclideanSpace ℂ J)) (v : EuclideanSpace ℂ J) (j : J) :
    L v j = ∑ i, v i * L (EuclideanSpace.basisFun J ℂ i) j := by
  have h := (EuclideanSpace.basisFun J ℂ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr] at h
  have hk := congrArg (fun u => L u j) h
  simpa only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_eq_mul] using hk.symm

lemma Operators.apply (hF : Operators θ m F) (hV : States θ k V) :
    States θ (k+m) (fun x => F x (V x)) := by
  intro j
  simp only [columns (F _) (V _) j]
  exact Degree.sum (F:=fun i x => V x i * F x (EuclideanSpace.basisFun J ℂ i) j)
    univ (fun i _ => (hV i).product (hF (EuclideanSpace.basisFun J ℂ i) j))

lemma States.pairing (hV : States θ k V) (hU : States θ m U) :
    Degree θ (m+k) (fun x => inner ℂ (V x) (U x)) := by
  have he (x) : inner ℂ (V x) (U x) = ∑ i, U x i * conj (V x i) := rfl
  simp only [he]
  exact Degree.sum (F:=fun i x => U x i * conj (V x i)) univ
    (fun i _ => (hU i).product (hV i).conjugate)

lemma Operators.evaluate (hF : Operators θ m F) (hV : States θ k V) :
    Degree θ (2*k+m) (fun x => inner ℂ (V x) (F x (V x))) := by
  rw [show 2*k+m = k+m+k by omega]
  exact hV.pairing (hF.apply hV)

end QGCT.Quantum.SatCorrelation
