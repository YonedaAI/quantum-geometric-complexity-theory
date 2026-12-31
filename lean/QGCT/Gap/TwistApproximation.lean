module

public import QGCT.Gap.TwistPacking
public import QGCT.Gap.DenTogether

/-!
# Joint primal and dual approximation at every prescribed scale

Apply the three-incidence rounding estimate to an optimal
fractional packing. Together with independent rounding of the
cover, this bounds the total gap in gate units independently
of the scale and the number of restored pools.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Priority

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b d : ℕ} {F : Family n} {w : Triple n → ℕ}

theorem rescale (h : Capacity F d w) (hd : 0 < d) (b : ℕ) :
    ∃ p : SubmodPrice n b, (b:ℝ)/d * (d*F.card + ((∑ t ∈ F, w t : ℕ) : ℝ)) ≤
      (p.value (outputs F) : ℝ) + F.card*loss := by
  let z := (b:ℝ)/d
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z*d = b := div_mul_cancel₀ _ (Nat.cast_pos.mpr hd).ne'
  let x t := z * (w t:ℝ)
  have hp (t) : 0 ≤ x t := mul_nonneg hz (Nat.cast_nonneg _)
  have hc (j : Pair n) : load eligible F x j ≤ (b:ℝ) := by
    have ht : load eligible F x j = z * pairLoad F w j := by
      simp only [load,pairLoad,Nat.cast_sum,mul_sum]
      exact sum_congr rfl fun t _ => by by_cases hj : Hit t j <;> simp [hj,x]
    rw [ht]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h j)) hz).trans_eq he
  obtain ⟨u,hu,hs⟩ := rounded F eligible x (fun _ => b) hp RandomRound.eligible_size hc
  have hr : Capacity F b u := by simpa [Capacity,pairLoad] using hu
  refine ⟨hr.price,?_⟩
  rw [hr.price_value,Nat.cast_add,Nat.cast_mul]
  change z * _ ≤ _
  rw [mul_add,← mul_assoc,he,Nat.cast_sum,mul_sum,add_assoc]
  exact add_le_add le_rfl hs

theorem approximate (F : Family n) (b : ℕ) :
    ∃ p : SubmodPrice n b, b*maximumPrice (outputs F) ≤
      (p.value (outputs F) : ℝ) + F.card*loss := by
  obtain ⟨d,hd,q,hq⟩ := maximumPrice_attained (outputs F)
  obtain ⟨w,hw,h⟩ := integral_packing_of_price q F
  obtain ⟨p,hp⟩ := rescale hw hd b
  refine ⟨p,le_trans ?_ hp⟩
  rw [← hq,mul_div_assoc']
  rw [← div_mul_eq_mul_div]
  rw [Nat.mul_comm] at h
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

theorem joint (F : Family n) (b : ℕ) :
    ∃ p : SubmodPrice n b, b*maximumPrice (outputs F) ≤
        (p.value (outputs F) : ℝ) + F.card*loss ∧
      ∀ R, (Slices.Cut.reserveCost (outputs F) R b : ℝ) ≤
        (p.value (outputs F) : ℝ) + F.card*(loss + 8/27) := by
  obtain ⟨p,hp⟩ := approximate F b
  refine ⟨p,hp,?_⟩
  intro R
  rw [Polarity.reserve_original]
  linarith [RandomRound.upper F b]

end QGCT.Gap.Cover.Priority
