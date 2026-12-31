module

public import QGCT.Masking.NoiseTransfer

/-!
# From small Walsh discrepancies to small integer variation

All sums are unnormalized. Orthogonality gives the mean square
discrepancy over all parity tests on the observed labels. Integrality
then bounds the sum of absolute count discrepancies by that mean.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Positions.Stencil Rigidity

namespace Noise

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

def test (u y : X → Bool) : ℤ := ∏ x, zs (u x && y x)

theorem orthogonal (u v : X → Bool) :
    ∑ y, test u y * test v y = if u = v then (2:ℤ)^Fintype.card X else 0 := by
  have he (a b : Bool) :
      ∑ t : Bool, zs (a && t) * zs (b && t) = if a = b then (2 : ℤ) else 0 := by
    cases a <;> cases b <;> decide
  have hh := Fintype.prod_sum (fun (x : X) (t : Bool) => zs (u x && t) * zs (v x && t))
  simp only [test,← prod_mul_distrib]
  rw [← hh]
  simp only [he,prod_ite_zero]
  simp [funext_iff]

def bias (R P : I → X → Bool) (S : Finset X) (y : X → Bool) : ℤ :=
  ∑ u ∈ supp R P S, mass R P S u * test u y

theorem energy (R P : I → X → Bool) (S : Finset X) :
    ∑ y, (bias R P S y)^2 =
      (2:ℤ)^Fintype.card X * ∑ u ∈ supp R P S, (mass R P S u)^2 := by
  let M := mass R P S
  have he (u v : X → Bool) :
      ∑ y, M u * test u y * (M v * test v y) =
        M u * M v * (if u = v then (2:ℤ)^Fintype.card X else 0) := by
    rw [← orthogonal,mul_sum]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp only [bias,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  change ∑ v ∈ supp R P S, (∑ y, M v * test v y * (M u * test u y)) = _
  simp only [he,mul_ite,mul_zero,sum_ite_eq',ite_eq_left hu]
  exact mul_comm _ _

theorem variation_energy (R P : I → X → Bool) (S : Finset X) :
    (2:ℤ)^Fintype.card X * variation R P S ≤ ∑ y, (bias R P S y)^2 := by
  rw [energy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro u hu
  have h : (1:ℤ) ≤ |mass R P S u| := Int.add_one_le_of_lt (abs_pos.mpr (mem_supp.mp hu))
  exact (le_mul_of_one_le_right (abs_nonneg _) h).trans (by rw [← sq,sq_abs])

theorem variation_le {R P : I → X → Bool} {S : Finset X} {r : ℕ}
    (h : ∀ y, (bias R P S y)^2 ≤ (r:ℤ)) : variation R P S ≤ r := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2^Fintype.card X)
  refine (variation_energy R P S).trans ((sum_le_sum fun y _ => h y).trans ?_)
  simp

omit [Fintype I] in
theorem test_sample (R : I → X → Bool) (S : Finset X) (i : I) (y : X → Bool) :
    test (sample R S i) y = ∏ x ∈ S.filter (fun x => y x), zs (R i x) := by
  rw [test,← prod_subset (subset_univ (S.filter (fun x => y x))) (fun x _ hx => ?_)]
  · apply prod_congr rfl
    intro x hx
    obtain ⟨hs,hy⟩ := mem_filter.mp hx
    simp [hy,sample,clip_apply _ hs]
  by_cases hs : x ∈ S
  · have hh : y x ≠ true := fun he => hx (mem_filter.mpr ⟨hs,he⟩)
    simp [hh]
  simp [sample,clip,hs]

theorem bias_eq (R P : I → X → Bool) (S : Finset X) (y : X → Bool) :
    bias R P S y = (∑ i, ∏ x ∈ S.filter (fun x => y x), zs (R i x)) -
      ∑ i, ∏ x ∈ S.filter (fun x => y x), zs (P i x) := by
  have he := difference_sum (sample R S) (sample P S) (fun u => test u y)
  simp only [test_sample] at he
  exact he.symm

end Noise

end QGCT.Masking
