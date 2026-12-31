module

public import QGCT.NameGrowth.States

/-!
# Exact readout in the basis of input labels

Each input occupies its own basis state. A query accepts the coordinate
subspace on which its prescribed sign is positive.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix
open scoped ComplexOrder

namespace QGCT.NameGrowth

theorem basis_reads {I J : Type*} [Fintype I] [DecidableEq I]
    (z : J → I → ℝ) (hz : ∀ j i, z j i = 1 ∨ z j i = -1) :
    ∃ (ρ : I → Matrix I I ℂ) (E : J → Matrix I I ℂ),
      (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
      (∀ j, (E j).PosSemidef ∧ (1-E j).PosSemidef) ∧
      ∀ j i, 2 * (ρ i * E j).trace.re - 1 = z j i := by
  let ρ (i : I) : Matrix I I ℂ := diagonal fun u => if u = i then 1 else 0
  let E (j : J) : Matrix I I ℂ := diagonal fun u => if z j u = 1 then 1 else 0
  refine ⟨ρ,E,?_,?_,?_⟩
  · intro i
    refine ⟨PosSemidef.diagonal ?_,by simp [ρ]⟩
    intro u
    change (0:ℂ) ≤ if u = i then 1 else 0
    split <;> simp
  · intro j
    constructor
    · apply PosSemidef.diagonal
      intro u
      change (0:ℂ) ≤ if z j u = 1 then 1 else 0
      split <;> simp
    unfold E
    rw [←diagonal_one,diagonal_sub]
    apply PosSemidef.diagonal
    intro u
    change (0:ℂ) ≤ 1 - (if z j u = 1 then 1 else 0)
    split <;> simp
  intro j i
  unfold ρ E
  rw [diagonal_mul_diagonal,trace_diagonal]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rcases hz j i with h|h <;> norm_num [h]

end QGCT.NameGrowth
