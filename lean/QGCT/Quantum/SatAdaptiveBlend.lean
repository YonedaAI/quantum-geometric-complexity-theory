module

public import QGCT.Quantum.SatAdaptiveBinary
public import QGCT.Quantum.SatConditionalTop

/-!
# Energy-weighted mixed states of observations
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

open Cslib Cslib.Quantum Matrix
open QGCT.Quantum.SatNeighbor QGCT.Quantum.SatConditional
open scoped Classical BigOperators ComplexOrder

variable {n : ℕ} {H : Type} [Fintype H] [DecidableEq H]
    {p : BitString n → ℝ} {ρ : BitString n → Matrix H H ℂ}
    {A B U : Finset (BitString n)}

def pool (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) := ∑ x ∈ A, p x ^ 2 • ρ x

/-- An empty or zero-weight cell can borrow any normalized state. Its
contribution to all identities below vanishes. -/
def blend (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) :=
  if energy p A = 0 then ρ 0 else (energy p A)⁻¹ • pool ρ p A

lemma zero_at (h : energy p A = 0) {x : BitString n} (hx : x ∈ A) : p x ^ 2 = 0 :=
  le_antisymm ((single_le_sum (s:=A) (f:=fun x => p x ^ 2)
    (fun _ _ => sq_nonneg _) hx).trans_eq h) (sq_nonneg _)

omit [Fintype H] [DecidableEq H] in
lemma scaled_blend (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) :
    energy p A • blend ρ p A = pool ρ p A := by
  unfold blend
  split
  · rename_i h
    rw [h,zero_smul]
    exact (sum_eq_zero fun x hx => by rw [zero_at h hx,zero_smul]).symm
  rename_i h
  exact smul_inv_smul₀ h _

omit [DecidableEq H] in
lemma blend_density (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ)
    (A : Finset (BitString n)) : IsDensityMatrix (blend ρ p A) := by
  unfold blend
  split
  · exact hρ _
  rename_i h
  refine ⟨(show (pool ρ p A).PosSemidef from
    posSemidef_sum _ (fun x _ => (hρ x).posSemidef.smul (sq_nonneg _))).smul
      (inv_nonneg.mpr (energy_nonneg p A)),?_⟩
  rw [Matrix.trace_smul,pool,Matrix.trace_sum]
  simp only [Matrix.trace_smul,(hρ _).trace_eq_one]
  rw [← sum_smul]
  exact inv_smul_smul₀ h _

omit [Fintype H] [DecidableEq H] in
lemma blend_split (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (hd : Disjoint B U) :
    (energy p B + energy p U) • blend ρ p (B ∪ U) =
      energy p B • blend ρ p B + energy p U • blend ρ p U := by
  rw [← energy_join p hd,scaled_blend,scaled_blend,scaled_blend]
  exact sum_union hd

lemma blend_prob (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) (M : POVM Bool H) :
    energy p A * M.densityProb (blend ρ p A) true =
      ∑ x ∈ A, p x ^ 2 * M.densityProb (ρ x) true := by
  rw [← M.densityProb_smul,scaled_blend,pool]
  induction A using Finset.induction_on with
  | empty => simp [POVM.densityProb]
  | insert i A hi ih => rw [sum_insert hi,sum_insert hi,M.densityProb_add,M.densityProb_smul,ih]


end QGCT.Quantum.SatAdaptive
