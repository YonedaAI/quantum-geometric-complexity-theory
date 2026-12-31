module

public import QGCT.Gap.PeriodIncidence
public import QGCT.Gap.TwistEstimate
public import QGCT.Gap.SpectrumLaw

/-!
# Equal fractional optima from a shared Boolean computation

The finite optimum already yields a fractional cover and a
dual price. After converting the latter to a packing, both
fractional objectives agree exactly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

def edges (F : Family n) (i : F) := eligible i.val

theorem rows_sum {α : Type} [AddCommMonoid α] (F : Family n) (g : Triple n → α) :
    (∑ i : F, g i.val) = ∑ i ∈ F, g i := by
  rw [← F.sum_attach]
  rfl

theorem objective (F : Family n) :
    ∃ b : ℕ, 0 < b ∧ ∃ w, Capacity F b w ∧
      (∑ t ∈ F, (w t:ℝ)/b) = maximumPrice (outputs F) - F.card := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained (outputs F)
  obtain ⟨w,hw,h⟩ := packing_price p F
  refine ⟨b,hb,w,hw,?_⟩
  have he : (hw.price.value (outputs F):ℝ)/b = maximumPrice (outputs F) :=
    le_antisymm (price_le_maximum hw.price hb _) (hp.symm.trans_le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg b)))
  rw [hw.price_value,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_div,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hb).ne'] at he
  rw [← sum_div]
  linarith

theorem optimum (F : Family n) : ∃ x y, Incidence.Optimum (edges F) x y := by
  obtain ⟨x,hx,he⟩ := (fractional_least F).1
  obtain ⟨b,hb,w,hw,hq⟩ := objective F
  let y (i : F) := (w i.val:ℝ)/b
  refine ⟨x,y,hx.1,fun i => hx.2 i.val i.property,?_,?_,?_⟩
  · intro i
    unfold y
    positivity
  · intro D
    have ht : Incidence.load (edges F) y D = (pairLoad F w D:ℝ)/b := by
      rw [Incidence.load,pairLoad,Nat.cast_sum,sum_div,← rows_sum]
      exact sum_congr rfl fun i _ => by by_cases h : Hit i.val D <;> simp [edges,y,h]
    rw [ht,div_le_iff₀ (Nat.cast_pos.mpr hb),one_mul]
    exact_mod_cast hw D
  rw [he,← hq,← rows_sum]

theorem period_size (F : Family n) :
    ∏ i : F, (edges F i).card = 3^F.card := by
  simp [edges,RandomRound.eligible_size]

end QGCT.Gap.Cover.Determinants
