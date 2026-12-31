module

public import QGCT.Catalog.SATCharge

/-!
# A distributional time–space lower bound at constant error

On the uniform inner-product panel the output correlation controls
the mean input-head movement times the effective snapshot width.
An error fraction at most a third forces a charge proportional to
the length of the middle segment times the dimension.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

variable {q : ℕ}

variable {g : Point d → Bool} (H : Panel M p q g T S) {j a : ℕ}

def expense (M : MultiTapeTM k Bool Q) (p q T S : ℕ) (z : Point d) :=
  costBits k Q T S * moveStepCount M (input p q z) T

theorem Panel.spend (z : Point d) :
    (∑ r : Mark p q, H.charge r z) ≤ expense M p q T S z := by
  have hh := sum_crossingCount_le_moveStepCount M (input p q z) T
    (univ.image (@cut p q d))
  rw [sum_image (cut_inj d).injOn] at hh
  unfold charge expense
  rw [← mul_sum]
  simpa only [stamp,live,List.length_map,crossingCount] using Nat.mul_le_mul_left (costBits k Q T S) hh

theorem expenses (M : MultiTapeTM k Bool Q) (d p q T S : ℕ) :
    (∑ z : Point d, (expense M p q T S z : ℝ)) ≤
      population d * (↑(costBits k Q T S * T : ℕ) : ℝ) := by
  unfold population
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun z _ => Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ (moveStepCount_le M _ _)))

def missed (g : Point d → Bool) := univ.filter (fun z => g z ≠ target z)

theorem total_eq (g : Point d → Bool) :
    total g = population d - 2 * (missed g).card := by
  have he (z : Point d) : score g z = 1 - 2 * (if g z ≠ target z then (1:ℝ) else 0) := by
    rw [score_eq]
    by_cases h : g z = target z <;> norm_num [h]
  simp only [total,he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← mul_sum,sum_boole,missed,population]

theorem accuracy (g : Point d → Bool) :
    population d ≤ 3*total g ↔ 3*(missed g).card ≤ Fintype.card (Point d) := by
  rw [total_eq]
  have he : 3*(missed g).card ≤ Fintype.card (Point d) ↔
      3*((missed g).card : ℝ) ≤ population d := by unfold population; norm_cast
  rw [he]
  constructor <;> intro h <;> linarith

variable [Finite Q]
include H

theorem Panel.correlation (hj : 0 < j) (ha : j+2*a ≤ d) :
    (gapLength p q : ℝ)*j * (total g - population d/2^a) ≤
      ∑ z : Point d, (expense M p q T S z : ℝ) := by
  have hx := sum_le_sum (s := univ) (fun r _ => H.pressure r hj ha)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,sum_comm] at hx
  refine hx.trans (sum_le_sum fun z _ => ?_)
  exact_mod_cast H.spend z

theorem Panel.average (hd : 16 ≤ d) (hg : population d ≤ 3*total g) :
    (gapLength p q : ℝ) * d * population d ≤
      8 * ∑ z : Point d, (expense M p q T S z : ℝ) := by
  have hu := H.correlation (show 0 < d-6 by omega) (show d-6+2*3 ≤ d by omega)
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have ht : (↑(d-6) : ℝ) = (d:ℝ)-6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hz := population_pos d
  have hf : (d : ℝ)*population d ≤ 8*(↑(d-6) : ℝ)*(total g - population d/2^3) := by
    rw [ht]
    nlinarith [mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ (d:ℝ)-6 by linarith)]
  nlinarith only [hu,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (gapLength p q))]

theorem Panel.product (hd : 16 ≤ d) (hg : 3*(missed g).card ≤ Fintype.card (Point d)) :
    gapLength p q * d ≤ 8 * (costBits k Q T S*T) := by
  have hu := H.average hd ((accuracy _).mpr hg)
  have hv := expenses M d p q T S
  have he : (gapLength p q : ℝ)*d ≤ 8*(↑(costBits k Q T S * T : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_right _ (population_pos d)
    nlinarith only [hu,hv]
  exact_mod_cast he

end Parity

end QGCT.Catalog.Split
