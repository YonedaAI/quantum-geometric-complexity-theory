module

public import QGCT.Masking.NoiseRiesz

/-!
# Logarithmic loss for detection from entrywise errors

Suppose every unnormalized parity discrepancy on the labels S has
absolute value at most E ≤ 2^k. If the discrepant patterns detect
all parities on S, then |S| ≤ 8 k E. This uses integral row counts.
The discrepancy transform itself can take arbitrary integer values.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    {R P : I → X → Bool} {S : Finset X} {B : Finset (X → Bool)} {E : ℝ}

theorem real_variation_bound (h : ∀ y, |(bias R P S y : ℝ)| ≤ E) :
    (variation R P S : ℝ) ≤ E^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^Fintype.card X)
  have he := Int.cast_le (R := ℝ) |>.mpr (variation_energy R P S)
  push_cast at he
  apply he.trans
  have hh (y) : (bias R P S y : ℝ)^2 ≤ E^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h y) _
  refine (sum_le_sum fun y _ => hh y).trans ?_
  simp

theorem subset_variation (hi : Set.InjOn (rowSum (X := X)) ↑B.powerset)
    (R P : I → X → Bool) (S : Finset X) :
    ∑ A ∈ B.powerset, |(mass R P S (rowSum A) : ℝ)| ≤ (variation R P S : ℝ) := by
  have hh : (variation R P S : ℝ) = ∑ u, |(mass R P S u : ℝ)| := by
    simp only [variation,Int.cast_sum,Int.cast_abs]
    apply sum_subset (subset_univ _)
    intro u _ hu
    simp only [mem_supp,not_not] at hu
    simp [hu]
  rw [hh,← sum_image (f := fun u => |(mass R P S u : ℝ)|) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem singleton_patterns (X : Type*) [Fintype X] (B : Finset (X → Bool)) :
    (B.powerset.filter fun A => #A = 1) = B.image (fun u => ({u} : Finset (X → Bool))) := by
  ext A
  simp only [mem_filter,mem_powerset,card_eq_one,mem_image]
  constructor
  · rintro ⟨hs,u,rfl⟩
    exact ⟨u,hs (mem_singleton_self _),rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨singleton_subset_iff.mpr hu,u,rfl⟩

theorem detector_bound {k : ℕ} (hk : 0 < k) (he : E ≤ 2^k)
    (h : ∀ y, |(bias R P S y : ℝ)| ≤ E)
    (hi : Set.InjOn (rowSum (X := X)) ↑B.powerset) (hb : B ⊆ supp R P S) :
    (#B : ℝ) ≤ 8*k*E := by
  let w := fun u => if mass R P S u < 0 then (-1:ℝ) else 1
  have hw (u) : |w u| = 1 := by unfold w; split <;> norm_num
  let c := fun A : Finset (X → Bool) => (∏ u ∈ A, w u) * (mass R P S (rowSum A) : ℝ)
  have hc : ∑ A ∈ B.powerset, |c A| ≤ E^2 := by
    simp only [c,abs_mul,abs_prod,hw,prod_const_one,one_mul]
    exact (subset_variation hi _ _ _).trans (real_variation_bound h)
  have h₀ : 0 ≤ E := (abs_nonneg _).trans (h (fun _ => false))
  have he' := Center.slope (j := Finset.card) h₀ hk he hc (fun t ht => riesz_bound hi hw ht h)
  apply le_trans _ he'
  rw [singleton_patterns,sum_image (by
    intro u _ v _ h
    simpa using h : Set.InjOn (fun u => ({u} : Finset (X → Bool))) ↑B)]
  apply le_trans _ (le_abs_self _)
  calc
    _ = ∑ _ ∈ B, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro u hu
      have hh : rowSum {u} = u := by funext; simp [rowSum]
      have hm := mem_supp.mp (hb hu)
      simp only [c,prod_singleton,hh,w]
      split
      · simp only [neg_one_mul]
        exact_mod_cast (show 1 ≤ -mass R P S u by omega)
      · simp only [one_mul]
        exact_mod_cast (show 1 ≤ mass R P S u by omega)

theorem Detect.bound {k : ℕ} (hd : Detect S (supp R P S)) (hk : 0 < k) (he : E ≤ 2^k)
    (h : ∀ y, |(bias R P S y : ℝ)| ≤ E) : (#S : ℝ) ≤ 8*k*E := by
  obtain ⟨B,hb,hc,hi⟩ := hd.basis
  exact (Nat.cast_le.mpr hc).trans (detector_bound hk he h hi hb)

/-- Entrywise analogue of `Bounded.branch` for arbitrary binary tables. -/
theorem parity_branch {d m r k : ℕ}
    (h : ∀ S, #S ≤ d → ∀ y, |(bias R P S y : ℝ)| ≤ E)
    (hk : 0 < k) (he : E ≤ 2^k) (hr : 8 * (k:ℝ) * E ≤ r)
    (hs : E^2 < 2 * Fintype.card I) (hc : r + 1 + m ≤ d) :
    ∃ A B, A.Nonempty ∧ B.Nonempty ∧ Aligned R P A B m := by
  obtain ⟨S,hS,hd,hst⟩ := detecting_stable R P d
  have hh := h S hS
  have hsr : #S ≤ r := Nat.cast_le.mp ((hd.bound hk he hh).trans hr)
  have hv : variation R P S < 2 * Fintype.card I := by
    exact_mod_cast (real_variation_bound hh).trans_lt hs
  exact hst.branch hv (by omega)

end Noise

end QGCT.Masking
