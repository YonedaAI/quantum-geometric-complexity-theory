module

public import QGCT.Gap.PeriodCoins

/-!
# Independent exponential lower bounds for both transients

For every pair k,l we realize a common Boolean pool in
O(k+l+1) inputs and outputs with an integral limiting price.
Its exact first affine tails for batch cost and payment
start at 4^k + 2^k and 4^l + 2^l, respectively. These lower
bounds hold for every positive period and real increment.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum Slices.Cut

namespace Coins

variable {a C T d k l : ℕ} {f g : ℕ → ℝ}

def Starts (u : ℕ → ℕ) (P : ℝ) (C : ℕ) :=
  ∀ d : ℕ, 0 < d → ∀ (T : ℕ) (c : ℝ),
    (∀ N, T ≤ N → (u (N+d):ℝ) = u N + c) ↔ C ≤ T ∧ c = d*P

theorem Last.batch (h : Last (excess (outputs F)) C) (R : ℕ) :
    Starts (reserveCost (outputs F) R) (maximumPrice (outputs F)) C := by
  intro d hd T c
  have he : Tail (excess (outputs F)) T d ↔
      ∀ N, T ≤ N → (reserveCost (outputs F) R (N+d):ℝ) =
        reserveCost (outputs F) R N + d * maximumPrice (outputs F) := by
    unfold Tail excess
    simp only [Polarity.reserve_original,Nat.cast_add,add_mul]
    refine forall_congr' fun N => imp_congr_right fun _ => ?_
    constructor <;> intro hu <;> linarith
  constructor
  · intro hu
    have hc := ((batch_recurrence F R d c).mp ⟨T,hu⟩).1
    subst c
    exact ⟨(h.tail hd).mp (he.mpr hu),rfl⟩
  rintro ⟨ht,rfl⟩
  exact he.mp ((h.tail hd).mpr ht)

theorem Last.price (h : Last (shortfall (outputs F)) C) :
    Starts (payment (outputs F)) (maximumPrice (outputs F)) C := by
  intro d hd T c
  have he : Tail (shortfall (outputs F)) T d ↔
      ∀ N, T ≤ N → (payment (outputs F) (N+d):ℝ) =
        payment (outputs F) N + d * maximumPrice (outputs F) := by
    unfold Tail shortfall
    simp only [Nat.cast_add,add_mul]
    refine forall_congr' fun N => imp_congr_right fun _ => ?_
    constructor <;> intro hu <;> linarith
  constructor
  · intro hu
    have hc := ((payment_recurrence F d c).mp ⟨T,hu⟩).1
    subst c
    exact ⟨(h.tail hd).mp (he.mpr hu),rfl⟩
  rintro ⟨ht,rfl⟩
  exact he.mp ((h.tail hd).mpr ht)

theorem width (k : ℕ) (i : Fin 2) :
    generators (2^k+1) i < 2^(k+2) := by
  unfold generators
  rw [pow_add]
  have : 0 < 2^k := by positivity
  omega

theorem amount (k : ℕ) : conductor (2^k+1) = 4^k+2^k := by
  rw [conductor,Nat.add_sub_cancel,Nat.add_mul,one_mul,← pow_two,← pow_mul,mul_comm k,
    pow_mul]
  rfl

theorem exponential (k l : ℕ) :
    ∃ F : Family (846 + 136*k + 108*l),
      F.card ≤ 1724 + 192*k + 312*l ∧
      maximumPrice (outputs F) = ↑(F.card + 659 + 88*k + 104*l : ℕ) ∧
      (∀ R, Starts (reserveCost (outputs F) R) (maximumPrice (outputs F)) (4^k+2^k)) ∧
      Starts (payment (outputs F)) (maximumPrice (outputs F)) (4^l+2^l) ∧
      Last (fun N => (defect (outputs F) N:ℝ)) (max (4^k+2^k) (4^l+2^l)) := by
  have hs : Bits.Dim 2 (k+2) 2 (l+2) = 846 + 136*k + 108*l := by rw [Bits.size]; ring
  rw [← hs]
  obtain ⟨F,hf,hp,hr⟩ := Bits.realize (width k) ⟨0,by unfold generators; positivity⟩
    (width l) ⟨0,by unfold generators; positivity⟩
  have hx : Last (excess (outputs F)) (4^k+2^k) := by
    rw [← amount]
    exact last_of_iff (by have : 0 < 2^k := (by positivity); omega)
      fun N => (excess_zero F 0 N).trans (hr.exact 0 N)
  have hy : Last (shortfall (outputs F)) (4^l+2^l) := by
    rw [← amount]
    exact last_of_iff (by have : 0 < 2^l := (by positivity); omega)
      fun N => (shortfall_zero _ N).trans (hr.prices N)
  refine ⟨F,hf.trans_eq (by ring),?_,hx.batch,hy.price,?_⟩
  · rw [hp,Nat.cast_inj]; ring
  rw [defect_cast]
  exact hx.add hy (excess_regular F).nonneg (shortfall_regular F).nonneg

end Coins

end QGCT.Gap.Cover.Determinants
