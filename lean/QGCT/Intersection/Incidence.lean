module

public import QGCT.Intersection.BoxMinor

/-!
# Exact overlaps of normalized event indicators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

namespace Indicator

variable [Fintype X] {A B : Set X} {d : ℝ}

abbrev Ambient (X : Type*) := EuclideanSpace ℝ (Option X)

def mass (A : Set X) := Real.sqrt (A.toFinset.card : ℝ)

theorem mass_sq (A : Set X) : mass A ^ 2 = A.toFinset.card :=
  Real.sq_sqrt (by positivity)

theorem mass_pos (A : Set X) : 0 ≤ mass A := Real.sqrt_nonneg _

theorem mass_one (h : A.Nonempty) : 1 ≤ mass A := by
  have hi : 1 ≤ A.toFinset.card := card_pos.mpr (Set.toFinset_nonempty.mpr h)
  have hc : (1:ℝ) ≤ A.toFinset.card := by exact_mod_cast hi
  nlinarith [mass_sq A,mass_pos A]

theorem mass_mono (h : A ⊆ B) : mass A ≤ mass B :=
  Real.sqrt_le_sqrt (by exact_mod_cast card_le_card (Set.toFinset_mono h))

def dir (d : ℝ) (A : Set X) : Ambient X :=
  WithLp.toLp 2 fun i => match i with
    | none => Real.sqrt d
    | some j => if j ∈ A then Real.sqrt (1-d) / mass A else 0

theorem overlap_exact (hd : 0 ≤ d) (hu : d ≤ 1) (A B : Set X) :
    inner ℝ (dir d A) (dir d B) = d + (1-d) *
      (mass (A ∩ B) / mass A) * (mass (A ∩ B) / mass B) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  have he : ∑ i : X, inner ℝ (dir d A (some i)) (dir d B (some i)) =
      ∑ _i ∈ (A ∩ B).toFinset, (Real.sqrt (1-d) / mass A) * (Real.sqrt (1-d) / mass B) := by
    have hfin : (A ∩ B).toFinset = univ.filter (fun i => i ∈ A ∧ i ∈ B) := by
      ext; simp
    rw [hfin,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [dir,ha,hb,mul_comm]
  have ht : mass (A ∩ B)^2 = ((A ∩ B).toFinset.card:ℝ) := by
    rw [mass_sq]
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    ext; simp
  rw [he,sum_const,nsmul_eq_mul,← ht]
  change inner ℝ (Real.sqrt d) (Real.sqrt d) + _ = _
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hd]
  rw [div_mul_div_comm,Real.mul_self_sqrt (sub_nonneg.mpr hu)]
  ring

theorem unit (hd : 0 ≤ d) (hu : d ≤ 1) (h : A.Nonempty) : ‖dir d A‖ = 1 := by
  have hm : mass A ≠ 0 := by linarith [mass_one h]
  have he := overlap_exact hd hu A A
  rw [real_inner_self_eq_norm_sq,Set.inter_self,div_self hm] at he
  nlinarith [norm_nonneg (dir d A)]

theorem overlap_sub (hd : 0 ≤ d) (hu : d ≤ 1) (h : B.Nonempty) (hs : B ⊆ A) :
    inner ℝ (dir d A) (dir d B) = d + (1-d)*(mass B / mass A) := by
  have hm : mass B ≠ 0 := by linarith [mass_one h]
  rw [overlap_exact hd hu,Set.inter_eq_self_of_subset_right hs,div_self hm,mul_one]

end Indicator
end QGCT.Intersection
