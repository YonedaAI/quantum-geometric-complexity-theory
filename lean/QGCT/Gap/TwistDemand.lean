module

public import QGCT.Gap.TwistPlan
public import QGCT.Gap.DenSeparation
public import QGCT.Gap.TwistCharges

/-!
# The reciprocal loss in batch size is simultaneous

An integer price with gate budget one reaches the limit.
Every positive batch up to an exponential threshold incurs
linear excess, including with any finite restored reserve.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k N : ℕ}

open Lists.Dyadic.Twist

namespace Strip

variable {D : Strip k} {v : Pairs (Size k)} {o : Mode k}

theorem reading (D : Strip k) (N : ℕ) :
    ∃ A : Reading D N, batchCost (outputs D.family) N = N*D.base + A.extra := by
  obtain ⟨v,hv,he⟩ := integer_attained D.family N
  let A : Reading D N := ⟨v,hv⟩
  refine ⟨A,?_⟩
  rw [integer_exact,base,mul_add,add_assoc,A.quota,← he]

theorem batch (ho : ∀ i, i.val = 0 → o i = false) (N : ℕ) :
    batchCost (outputs (twisted o).family) N = N*(twisted o).base ↔ 2^k ∣ N := by
  constructor
  · intro h
    obtain ⟨A,he⟩ := reading (twisted o) N
    exact A.divisible ho (by omega)
  rintro ⟨m,rfl⟩
  rw [Nat.mul_comm]
  exact (plan (solvable o ho m)).batch

theorem maximum (ho : ∀ i, i.val = 0 → o i = false) :
    maximumPrice (outputs (twisted o).family) = (twisted o).base := by
  obtain ⟨p,hp⟩ := (twisted o).payment
  apply le_antisymm
  · have h := ((bounded_overhead (outputs (twisted o).family)).choose_spec (2^k)).1
    rw [(batch ho _).mpr (dvd_refl _),Nat.cast_mul] at h
    exact le_of_mul_le_mul_left h (by positivity)
  simpa only [hp,Nat.cast_one,div_one] using price_le_maximum p Nat.one_pos
    (outputs (twisted o).family)

theorem all_budgets (ho : ∀ i, i.val = 0 → o i = false) {b : ℕ} (hb : 0 < b) :
    Block.Attains (twisted o).family b := by
  obtain ⟨p,hp⟩ := (twisted o).payment
  exact Block.unit ⟨p,by rw [maximum ho,hp,Nat.cast_one,div_one]⟩ hb

theorem reserve (ho : ∀ i, i.val = 0 → o i = false) (R N : ℕ) :
    Slices.Cut.reserveCost (outputs (twisted o).family) R N = N*(twisted o).base ↔
      2^k ∣ N := by rw [Polarity.reserve_original,batch ho]

variable {mode : Mode (Steps r)}

theorem loss (h : Hard r mode) (hb : 0 < N) (hl : N ≤ 2^r) (R : ℕ) :
    3*(N*(twisted mode).base) + r <
      3*Slices.Cut.reserveCost (outputs (twisted mode).family) R N := by
  obtain ⟨A,he⟩ := reading (twisted mode) N
  rw [Polarity.reserve_original,he]
  have := A.large h hb hl
  omega

theorem sharp (hr : 0 < r) :
    ∃ (F : Family (Size (Steps r))) (d : ℕ), Nat.card (outputs F) ≤ 384*r+26 ∧
      d = F.card + (176*r+12) ∧ maximumPrice (outputs F) = d ∧
      (∀ b, 0 < b → Block.Attains F b) ∧
      (∀ R N, Slices.Cut.reserveCost (outputs F) R N = N*d ↔ 2^(16*r+1) ∣ N) ∧
      (∀ R N, 0 < N → N ≤ 2^r →
        1794*(N*d) + d < 1794*Slices.Cut.reserveCost (outputs F) R N) ∧
      3*d+r < 3*poolCost (outputs F) := by
  obtain ⟨o,h⟩ := hard hr
  let D := twisted o
  refine ⟨D.family,D.base,?_,?_,maximum h.starts,fun _ => all_budgets h.starts,
    reserve h.starts,?_,?_⟩
  · rw [outputs_size]
    have := D.count
    unfold Steps at *
    omega
  · rw [base,index_size]
    unfold Steps
    omega
  · intro R N hb hl
    have hs : D.base ≤ 598*r := by
      have := D.base_le
      unfold Steps at *
      omega
    have ht := loss h hb hl R
    unfold D at *
    omega
  simpa only [Polarity.reserve_original,batchCost_one,one_mul] using
    loss h (N:=1) Nat.one_pos (Nat.two_pow_pos _) 0

end Strip

end QGCT.Gap.Cover.Separate.Chain
