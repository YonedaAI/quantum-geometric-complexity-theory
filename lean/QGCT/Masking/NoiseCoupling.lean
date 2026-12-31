module

public import QGCT.Masking.NoiseScale

/-!
# Bounding the variation by a permutation of the rows

A permutation may depend on the queried positions. Every unmatched
row contributes at most two to the sum of absolute count gaps.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Positions.Stencil

namespace Noise

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

theorem coupling {R P : I → X → Bool} {S : Finset X} (e : Equiv.Perm I) (D : Finset I)
    (h : ∀ i, i ∉ D → ∀ x ∈ S, R i x = P (e i) x) :
    variation R P S ≤ 2 * (#D : ℤ) := by
  classical
  let p : (X → Bool) → ℤ := fun u => if mass R P S u < 0 then -1 else 1
  have hp (u) : mass R P S u * p u = |mass R P S u| := by
    unfold p
    split
    · simpa using (abs_of_neg ‹mass R P S u < 0›).symm
    simpa using (abs_of_nonneg (le_of_not_gt ‹¬ mass R P S u < 0›)).symm
  have hvar : variation R P S = ∑ i, p (sample R S i) - ∑ i, p (sample P S i) := by
    rw [difference_sum,variation]
    exact sum_congr rfl fun u _ => (hp u).symm
  rw [hvar,← Equiv.sum_comp e (fun i => p (sample P S i)),← sum_sub_distrib]
  refine (sum_le_sum (g := fun i => if i ∈ D then (2:ℤ) else 0) ?_).trans ?_
  · intro i _
    by_cases hi : i ∈ D
    · rw [ite_eq_left hi]
      unfold p
      split <;> split <;> norm_num
    have he : sample R S i = sample P S (e i) := by
      funext x
      by_cases hx : x ∈ S
      · simp [sample,hx,h i hi x hx]
      simp [sample,clip,hx]
    rw [he,sub_self,ite_eq_right hi]
  rw [← sum_filter]
  simp [mul_comm]

variable {n : ℕ}

def Thin (f : BooleanFunction n) : Prop :=
  ∀ v ≠ origin n, pairCount f v ≤ 2

def hits (f : BooleanFunction n) (a x : BitString n) := f (shift a x) = true

instance decidableHits (f : BooleanFunction n) (a x : BitString n) :
    Decidable (hits f a x) := inferInstanceAs (Decidable (f (shift a x) = true))

def common (f : BooleanFunction n) (x y : BitString n) :=
  univ.filter fun a => hits f a x ∧ hits f a y

def collisions (f : BooleanFunction n) (S : Finset (BitString n)) :=
  S.biUnion fun x => (S.erase x).biUnion fun y => common f x y

theorem common_count (f : BooleanFunction n) (x y : BitString n) :
    #(common f x y) = pairCount f (shift x y) := by
  apply card_equiv (Rigidity.translate x)
  intro a
  have he : shift (shift x y) (shift x a) = shift a y := by
    funext
    simp [shift,Bool.xor_comm,Bool.xor_left_comm]
  rw [common,mem_filter,mem_filter,Rigidity.translate_apply,he,shift_comm x a]
  simp [hits]

theorem collisions_iff (f : BooleanFunction n) (S : Finset (BitString n)) (a : BitString n) :
    a ∈ collisions f S ↔ ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ hits f a x ∧ hits f a y := by
  simp only [collisions,mem_biUnion,common,mem_erase,mem_filter,mem_univ,true_and]
  grind

theorem Thin.card {f : BooleanFunction n} (hf : Thin f) (S : Finset (BitString n)) :
    #(collisions f S) ≤ #S * (#S - 1) := by
  let F := fun U : Finset (BitString n) => univ.filter fun a => ∀ x ∈ U, hits f a x
  have hu : collisions f S ⊆ (S.powersetCard 2).biUnion F := by
    intro a ha
    obtain ⟨x,hx,y,hy,hyx,h₁,h₂⟩ := (collisions_iff _ _ _).mp ha
    exact mem_biUnion.mpr ⟨{x,y},mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),
      card_eq_two.mpr ⟨x,y,hyx.symm,rfl⟩⟩,
      mem_filter.mpr ⟨mem_univ _,by simp [h₁,h₂]⟩⟩
  have hh (U) (hU : U ∈ S.powersetCard 2) : #(F U) ≤ 2 := by
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hU).2
    have he : F {x,y} = common f x y := by simp [F,common]
    rw [he,common_count]
    apply hf
    intro he
    apply hxy.symm
    rw [← shift_twice x y,he]
    funext
    simp [shift,origin]
  apply ((card_le_card hu).trans card_biUnion_le).trans
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,card_powersetCard,nsmul_eq_mul,Nat.choose_two_right]
  exact Nat.div_mul_le_self _ _

end Noise

end QGCT.Masking
