module

public import QGCT.Gap.PeriodOptimum
public import QGCT.Gap.SpectrumClassification

/-!
# A common exact batch and price budget at exponential scale

For m simultaneous three-input disjunctions a single positive
integer d works on both sides, with d squared at most 3^m.
This includes every prescribed number of restored pools.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum

theorem cover_bound {u : Pair n → ℕ}
    (hu : ∀ i : F, m ≤ ∑ D ∈ edges F i, u D) :
    batchCost (outputs F) m ≤ m*F.card + ∑ D, u D := by
  have h : Covers F m (pack u) := by
    intro T ht
    rw [multiplicity_pack]
    exact hu ⟨T,ht⟩
  simpa only [card_pack] using h.upper

theorem pack_bound {v : F → ℕ}
    (hv : ∀ D : Pair n, (∑ i : F, if D ∈ edges F i then v i else 0) ≤ m) :
    ∃ p : SubmodPrice n m, p.value (outputs F) = m*F.card + ∑ i, v i := by
  let w (t : Triple n) := if ht : t ∈ F then v ⟨t,ht⟩ else 0
  have he (i : F) : w i.val = v i := by simp [w,i.property]
  have hw : Capacity F m w := by
    intro D
    rw [pairLoad,← rows_sum]
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => by simp [he,edges])) (hv D)
  exact ⟨hw.price,by rw [hw.price_value,← rows_sum]; simp only [he]⟩

theorem exact_pair (F : Family n) :
    ∃ m : ℕ, 0 < m ∧ m^2 ≤ 3^F.card ∧
      ∃ p : SubmodPrice n m, batchCost (outputs F) m = p.value (outputs F) := by
  obtain ⟨x,y,h⟩ := optimum F
  obtain ⟨m,hm,hb,u,v,hu,hv,he⟩ := h.common
  obtain ⟨p,hp⟩ := pack_bound (F:=F) (v:=v) hv
  refine ⟨m,hm,hb.trans_eq (period_size F),p,le_antisymm ?_ ?_⟩
  · rw [hp,← he]
    exact cover_bound (F:=F) (u:=u) hu
  have ht := price_le_batch p hm (outputs F) m
  rw [mul_comm _ m] at ht
  exact Nat.le_of_mul_le_mul_left ht hm

theorem common (F : Family n) :
    ∃ m : ℕ, 0 < m ∧ m^2 ≤ 3^F.card ∧
      (∀ R, ExactAt (outputs F) R m) ∧ Budgets (outputs F) m := by
  obtain ⟨m,hm,hb,p,hp⟩ := exact_pair F
  have hs : (p.value (outputs F):ℝ) = m*maximumPrice (outputs F) := by
    refine le_antisymm ?_ ?_
    · rw [mul_comm]
      exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp (price_le_maximum p hm _)
    rw [← hp]
    exact ((bounded_overhead (outputs F)).choose_spec m).1
  exact ⟨m,hm,hb,fun _ => by rw [ExactAt,Polarity.reserve_original,hp,hs],p,hs⟩

theorem simultaneous (F : Family n) :
    ∃ m : ℕ, 0 < m ∧ m^2 ≤ 3^F.card ∧
      BatchSizes (outputs F) m ∧ Budgets (outputs F) m := by
  obtain ⟨m,hm,hb,he,hp⟩ := common F
  exact ⟨m,hm,hb,⟨0,he 0⟩,hp⟩

theorem necessary {U W : ℕ → Prop} (h : Realizes (outputs F) U W)
    {d e : ℕ} (hu : ∀ i, U i → d ∣ i) (hw : ∀ i, W i → e ∣ i) :
    (Nat.lcm d e)^2 ≤ 3^F.card := by
  obtain ⟨m,hm,hb,he,hp⟩ := simultaneous F
  rw [h.batch] at he
  rw [h.budget] at hp
  exact (Nat.pow_le_pow_left
    (Nat.le_of_dvd hm (Nat.lcm_dvd (hu m he) (hw m hp))) 2).trans hb

end QGCT.Gap.Cover.Determinants
