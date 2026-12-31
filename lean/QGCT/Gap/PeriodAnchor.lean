module

public import QGCT.Gap.PeriodCopies
public import QGCT.Gap.SpectrumSuccinct

/-!
# A comparison family with period three

Both finite errors are bounded above at every scale. They
are bounded below by one per copy off the multiples of three.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum

namespace Copies

variable {r d : ℕ}

structure Anchor (F : Family n) (d r : ℕ) : Prop where
  count : F.card ≤ 926*r
  rate : d ≤ 1280*r
  maximum : maximumPrice (outputs F) = d
  upper : ∀ N, batchCost (outputs F) N ≤ N*d+275*r
  lower : ∀ N, N*d ≤ payment (outputs F) N+251*r
  off_batch : ∀ N, ¬3 ∣ N → N*d+r ≤ batchCost (outputs F) N
  off_price : ∀ N, ¬3 ∣ N → payment (outputs F) N+r ≤ N*d
  on_batch : ∀ N, 3 ∣ N → batchCost (outputs F) N = N*d
  on_price : ∀ N, 3 ∣ N → payment (outputs F) N = N*d

theorem anchor_unit : ∃ (F : Family 457) (d : ℕ), Anchor F d 1 := by
  have hl : Nat.log 2 3 = 1 := by decide
  have h := Bits.principal (d:=3) (e:=3) (by decide) (by decide)
  rw [hl] at h
  obtain ⟨F,hf,hp,hr⟩ := h
  let d := F.card + 258 + 44*1 + 52*1
  change maximumPrice (outputs F) = d at hp
  have hs (N) : (batchCost (outputs F) N = N*d ↔ 3 ∣ N) := by
    have he := hr.exact 0 N
    rw [ExactAt,Polarity.reserve_original,hp] at he
    exact_mod_cast he
  have hb (N) : (payment (outputs F) N = N*d ↔ 3 ∣ N) := by
    have he := hr.prices N
    rw [payment_exact,hp] at he
    exact_mod_cast he
  refine ⟨F,d,by omega,by unfold d; omega,hp,?_,?_,?_,?_,
    fun N => (hs N).mpr,fun N => (hb N).mpr⟩
  · intro N
    have h := excess_bound F N
    have ht : (8*F.card+26)/27 ≤ 275*1 := by omega
    rw [excess,hp,sub_le_iff_le_add',← Nat.cast_mul,← Nat.cast_add] at h
    exact (Nat.cast_le.mp h).trans (Nat.add_le_add_left ht _)
  · intro N
    have h := shortfall_bound F N
    have ht : (27*F.card+99)/100 ≤ 251*1 := by omega
    rw [shortfall,hp,sub_le_iff_le_add',← Nat.cast_mul,← Nat.cast_add] at h
    exact (Nat.cast_le.mp h).trans (Nat.add_le_add_left ht _)
  · intro N hn
    have h := ((bounded_overhead (outputs F)).choose_spec N).1
    rw [hp,← Nat.cast_mul,Nat.cast_le] at h
    exact Nat.succ_le_of_lt (lt_of_le_of_ne h (Ne.symm (mt (hs N).mp hn)))
  intro N hn
  have h := payment_bound (outputs F) N
  rw [hp,← Nat.cast_mul,Nat.cast_le] at h
  exact Nat.succ_le_of_lt (lt_of_le_of_ne h (mt (hb N).mp hn))

theorem anchors (r : ℕ) : ∃ (F : Family (457*r)) (d : ℕ), Anchor F d r := by
  obtain ⟨F,d,h⟩ := anchor_unit
  refine ⟨copies F r,r*d,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [count,mul_comm]
    exact Nat.mul_le_mul_right _ (by have := h.count; omega)
  · rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by have := h.rate; omega)
  · rw [maximum,h.maximum,Nat.cast_mul]
  · intro N
    rw [batch]
    exact (Nat.mul_le_mul_left r (h.upper N)).trans_eq (by ring)
  · intro N
    rw [price]
    exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_left r (h.lower N)).trans_eq (by ring))
  · intro N hn
    rw [batch]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left r (h.off_batch N hn))
  · intro N hn
    rw [price]
    exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_left r (h.off_price N hn)).trans_eq
      (by ring))
  · intro N hn
    rw [batch,h.on_batch N hn]
    ring
  intro N hn
  rw [price,h.on_price N hn]
  ring

end Copies

end QGCT.Gap.Cover.Determinants
