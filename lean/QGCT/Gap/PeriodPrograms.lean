module

public import QGCT.Gap.PeriodPayment

/-!
# Integral optimizers for each finite Boolean scale

The inactive pair coordinates can be dropped even if the
integer multicover supplied by attainment had any.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Incidence

theorem optimum_cover (F : Family n) (N : ℕ) :
    ∃ u : Pair n → ℕ, Demand (edges F) N u ∧
      (∀ D ∈ inactive (edges F), u D = 0) ∧
      batchCost (outputs F) N = N*F.card + ∑ D, u D := by
  obtain ⟨t,ht,he⟩ := integer_attained F N
  let u (D : Pair n) := if D ∈ inactive (edges F) then 0 else t.count D
  have hu : Demand (edges F) N u := by
    intro i
    have hs : ∑ D ∈ edges F i, u D = multiplicity i.val t := by
      rw [← sum_count_eligible]
      apply sum_congr rfl
      intro D hD
      exact ite_eq_right fun h => (mem_inactive _ _).mp h i hD
    rw [hs]
    exact ht _ i.property
  refine ⟨u,hu,fun D hD => ite_eq_left hD,le_antisymm (cover_bound hu) ?_⟩
  rw [integer_exact,← he,← sum_count]
  apply Nat.add_le_add_left
  exact sum_le_sum fun D _ => by unfold u; split <;> omega

theorem price_bound {v : F → ℕ} (hv : Fits (edges F) N v) :
    N*F.card + (∑ i, v i) ≤ payment (outputs F) N := by
  obtain ⟨p,hp⟩ := pack_bound hv
  rw [← hp]
  exact le_payment p _

theorem optimum_pack (F : Family n) (N : ℕ) :
    ∃ v : F → ℕ, Fits (edges F) N v ∧
      payment (outputs F) N = N*F.card + ∑ i, v i := by
  obtain ⟨p,hp⟩ := payment_attained (outputs F) N
  obtain ⟨w,hw,h⟩ := integral_packing_of_price p F
  let v (i : F) := w i.val
  have hv : Fits (edges F) N v := by
    intro D
    have hD := hw D
    rw [pairLoad,← rows_sum] at hD
    simpa only [v,edges,mem_eligible] using hD
  refine ⟨v,hv,le_antisymm ?_ (price_bound hv)⟩
  rw [hp,mul_comm F.card,← rows_sum] at h
  exact h

def radius (m : ℕ) := Nat.sqrt (3^m)
def cutoff (m H : ℕ) := 3^m*H + (8*m+1)*radius m

theorem threshold_eq (F : Family n) (H : ℕ) :
    Incidence.threshold (edges F) H = cutoff F.card H := by
  have hw : width (edges F) = 8*F.card := by
    simp [width,edges,RandomRound.eligible_size]
    ring
  rw [Incidence.threshold,hw,squareBound,period_size]
  rfl


theorem peel {H : ℕ} (hg : defect (outputs F) N ≤ H)
    (ht : cutoff F.card H < N) :
    ∃ m, 0 < m ∧ m ≤ radius F.card ∧ m < N ∧ defect (outputs F) m = 0 ∧
      defect (outputs F) (N-m) = defect (outputs F) N := by
  obtain ⟨u,hu,hz,he⟩ := optimum_cover F N
  obtain ⟨v,hv,hp⟩ := optimum_pack F N
  obtain ⟨x,w,hr⟩ := realize (Nat.zero_lt_of_lt ht) hu hv
  have hs := defect_spec (outputs F) N
  have hd : ∑ j, u j ≤ (∑ i, v i) + H := by omega
  rw [← threshold_eq] at ht
  obtain ⟨m,hm,hl,hn,U,V,h⟩ := Incidence.drop hr hz hd ht
  rw [squareBound,period_size] at hl
  have ha := cover_bound h.cover
  have hb := price_bound h.pack
  have hh := h.equal
  have hm' : defect (outputs F) m = 0 := by
    have := defect_spec (outputs F) m
    omega
  refine ⟨m,hm,hl,hn,hm',le_antisymm ?_ ?_⟩
  · have := cover_bound h.rest
    have := price_bound h.left
    have := h.split_u
    have := h.split_v
    have := defect_spec (outputs F) (N-m)
    have : m*F.card+(N-m)*F.card = N*F.card := by
      rw [← add_mul,Nat.add_sub_of_le hn.le]
    omega
  have := defect_subadd (outputs F) m (N-m)
  rw [Nat.add_sub_of_le hn.le,hm',zero_add] at this
  exact this

end QGCT.Gap.Cover.Determinants
