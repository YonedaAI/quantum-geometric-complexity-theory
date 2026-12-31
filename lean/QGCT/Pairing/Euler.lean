module

public import QGCT.Pairing.Survivors

/-!
# Individual affine Euler products for the paired characters
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Pairing

open Langlands.Arithmetic Alignment
variable {I : Type*} [LinearOrder I] [Fintype I] {o i j : I} {g : I → Bool}

open PowerSeries

def mismatch (o : I) (g : I → Bool) (S : Finset I) (i : ↥(rows o)) : Bool :=
  decide (walsh g S ≠ walsh (reference o g i.val) S)

def series (q : ℕ) (o : I) (g : I → Bool) (S : Finset I) : PowerSeries ℂ :=
  affineL q (Phase.matrix (mismatch o g S))

theorem complement (o : I) (g : I → Bool) (S : Finset I) :
    (survivors o g S).card + Phase.count (mismatch o g S) = (rows o).card := by
  let p (i : I) := walsh g S = walsh (reference o g i) S
  have hx : Phase.count (mismatch o g S) = ((rows o).filter (fun i => ¬ p i)).card := by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨i.property, of_decide_eq_true (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro j hj
      exact ⟨⟨j,(mem_filter.mp hj).1⟩,mem_filter.mpr
        ⟨mem_univ _,decide_eq_true (mem_filter.mp hj).2⟩,rfl⟩
  rw [hx]
  exact card_filter_add_card_filter_not p

theorem factorization (q : ℕ) (o : I) (g : I → Bool) (S : Finset I) :
    series q o g S =
      ((1 + C (q : ℂ) * X) ^ ((rows o).card - (survivors o g S).card) *
       (1 - C (q : ℂ) * X) ^ (survivors o g S).card)⁻¹ := by
  rw [series,phase_affineL,Fintype.card_coe,← complement o g S,
      Nat.add_sub_cancel, Nat.add_sub_cancel_left]

theorem coefficient (q : ℕ) (o : I) (g : I → Bool) (S : Finset I) :
    coeff 1 (series q o g S) = (q : ℂ) * tracePair o g S := by
  rw [series,coeff_one_phase_affineL,Fintype.card_coe,trace_count,← complement o g S]
  push_cast
  ring

theorem total (q : ℕ) (ho : g o = false) :
    ∑ S ∈ (univ : Finset I).powerset, coeff 1 (series q o g S) =
      (q : ℂ) * (2 ^ Fintype.card I * (answer g : ℂ)) := by
  simp only [coefficient,← mul_sum, average ho]

theorem threshold {q : ℕ} (hq : q ≠ 0) (ho : g o = false) :
    coeff 1 (series q o g (rows o)) ≠ -(q : ℂ) * (rows o).card ↔ ∃ j, g j = true := by
  have h := (universal o (rows o)).mpr (Subset.refl _) g ho
  rw [← h, ← card_pos, coefficient,trace_count]
  set t := (survivors o g (rows o)).card
  have eq : (q : ℂ) * (2 * (t : ℂ) - (rows o).card) = -(q : ℂ) * (rows o).card ↔ t = 0 := by
    rw [mul_sub,neg_mul,sub_eq_add_neg, add_eq_right]
    simp [hq]
  exact (not_congr eq).trans Nat.pos_iff_ne_zero.symm
end QGCT.Pairing
