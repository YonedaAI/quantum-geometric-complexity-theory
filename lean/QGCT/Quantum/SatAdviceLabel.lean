module

public import QGCT.Quantum.SatAdviceCard

/-!
# Storing an additional classical label in the private register
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdvice

open Cslib Cslib.Quantum Matrix
open QGCT.Quantum.SatAdaptive QGCT.Quantum.SatNeighbor QGCT.Quantum.SatConditional
open scoped Classical BigOperators ComplexOrder

variable {n s : ℕ} {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {p : BitString n → ℝ} {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {A : Finset (BitString n)}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {θ : BitString n → I} {σ : BitString n → J}

/-- Put the classical label next to the receiver's private register
while preserving the transmitted space exactly. -/
def arrange (τ : Matrix ((D × Y) × J) ((D × Y) × J) ℂ) :=
  τ.submatrix (Equiv.prodAssoc D Y J).symm (Equiv.prodAssoc D Y J).symm

omit [DecidableEq D] [DecidableEq Y] [DecidableEq J] in
lemma trace_arrange (τ : Matrix ((D × Y) × J) ((D × Y) × J) ℂ) :
    (arrange τ).trace = τ.trace :=
  Fintype.sum_equiv (Equiv.prodAssoc D Y J).symm _ _ (fun _ => rfl)

def labeled (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ) (σ : BitString n → J)
    (x : BitString n) :=
  arrange (classicalQuantumState (PMF.pure (σ x)) (fun _ => ρ x))

omit [DecidableEq D] [DecidableEq Y] in
lemma labeled_density (hρ : ∀ x, IsDensityMatrix (ρ x)) (σ : BitString n → J)
    (x : BitString n) : IsDensityMatrix (labeled ρ σ x) := by
  have hd := isDensityMatrix_classicalQuantumState (PMF.pure (σ x)) (fun _ => hρ x)
  exact ⟨hd.posSemidef.submatrix _,(trace_arrange _).trans hd.trace_eq_one⟩

omit [DecidableEq D] [DecidableEq Y] [Fintype Y] [Fintype J] in
lemma reduced_label (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ) (σ : BitString n → J)
    (x : BitString n) :
    privateState (labeled ρ σ) x =
      classicalQuantumState (PMF.pure (σ x)) (fun _ => privateState ρ x) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : j = l
  · subst l
    simp [privateState,labeled,arrange,classicalQuantumState,partialTraceLeft_apply,
      Finset.smul_sum]
  simp [privateState,labeled,arrange,classicalQuantumState,partialTraceLeft_apply,
    Matrix.blockDiagonal_apply,h]

omit [DecidableEq D] [DecidableEq Y] [Fintype Y] [Fintype J] [Fintype I] in
lemma private_label (h : Private ρ (fun x => (θ x,σ x))) :
    Private (labeled ρ σ) (fun x => (θ x,σ x)) := by
  intro x y he
  rw [reduced_label,reduced_label,h x y he,show σ x = σ y from congrArg Prod.snd he]

theorem labeled_le (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (h : Private ρ (fun x => (θ x,σ x))) (p : BitString n → ℝ) :
    knowledge (labeled ρ σ) p θ ≤ fresh p σ θ + 2*s := by
  refine (conditioned (labeled_density hρ σ) p θ σ).trans (add_le_add_right ?_ _)
  exact (private_label h).size (labeled_density hρ σ) hs p


end QGCT.Quantum.SatAdvice
