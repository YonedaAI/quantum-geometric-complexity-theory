module

public import QGCT.Gap.PeriodAnchor
public import QGCT.Gap.PeriodMirror

/-!
# Simultaneous reversals of both finite objectives

At every small positive scale one family costs more and pays
less than the other. At arbitrarily large scales both orders
reverse. The asymptotic price is exactly the same.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum Slices.Cut

namespace Copies

variable {r d k a e : ℕ} {G : Family m} {A B : Family a}

/-- F costs more than G and pays less, with the specified margin. -/
structure Worse (F : Family n) (G : Family m) (e N : ℕ) : Prop where
  batch : batchCost (outputs G) N + e ≤ batchCost (outputs F) N
  price : payment (outputs F) N + e ≤ payment (outputs G) N

theorem Worse.all (h : Worse F G e N) (R R' : ℕ) :
    reserveCost (outputs G) R N + e ≤ reserveCost (outputs F) R' N := by
  rw [Polarity.reserve_original,Polarity.reserve_original]
  exact h.batch

theorem Worse.gap (h : Worse F G e N) :
    defect (outputs G) N + 2*e ≤ defect (outputs F) N := by
  have := h.batch
  have := h.price
  have := defect_spec (outputs G) N
  have := defect_spec (outputs F) N
  omega

structure Reverses (A B : Family a) (r : ℕ) : Prop where
  early : ∀ N, 0 < N → N ≤ 2^(1024*r) → Worse A B (2*r) N
  late : ∀ N, 2^(16*(1024*r)+1) ∣ N → ¬3 ∣ N → Worse B A (2*r) N
  again : ∀ N, 3 ∣ N → ¬ 2^(16*(1024*r)+1) ∣ N → Worse A B 2 N
  tie : ∀ N, 3 ∣ N → 2^(16*(1024*r)+1) ∣ N →
    defect (outputs A) N = 0 ∧ defect (outputs B) N = 0

theorem sizes (h : TwoSided.Profile F d k k) (N : ℕ) :
    batchCost (outputs F) N = N*d ↔ 2^(16*k+1) ∣ N := by
  simpa only [Polarity.reserve_original] using h.sizes 0 N

theorem budgets (h : TwoSided.Profile F d k k) (N : ℕ) :
    payment (outputs F) N = N*d ↔ 2^(16*k+1) ∣ N := by
  rcases N.eq_zero_or_pos with rfl|hn
  · have hp := (payment_exact (outputs F) 0).mp (price_zero _)
    simpa using hp
  have he : Budgets (outputs F) N ↔ 2^(16*k+1) ∣ N :=
    (price_iff _ hn).trans (h.budgets N hn)
  rw [payment_exact,h.maximum] at he
  exact_mod_cast he

theorem reversal (h : TwoSided.Profile F d (1024*r) (1024*r)) (g : Anchor G e r)
    (ha : Adjusted F G.card e A) (hb : Adjusted G F.card d B) : Reverses A B r := by
  constructor
  · intro N hp hl
    obtain ⟨p,hp'⟩ := payment_attained (outputs F) N
    have hs := h.primal 0 N hp hl
    rw [Polarity.reserve_original] at hs
    have ht := h.dual N hp hl p
    rw [hp'] at ht
    have := g.upper N
    have := g.lower N
    constructor
    · rw [hb.batch,ha.batch]
      omega
    rw [hb.paid,ha.paid]
    omega
  · intro N hd hg
    constructor
    · rw [ha.batch,hb.batch,(sizes h N).mpr hd]
      have := g.off_batch N hg
      omega
    rw [ha.paid,hb.paid,(budgets h N).mpr hd]
    have := g.off_price N hg
    omega
  · intro N hg hd
    constructor
    · rw [ha.batch,hb.batch,g.on_batch N hg]
      have ht := ((bounded_overhead (outputs F)).choose_spec N).1
      rw [h.maximum,← Nat.cast_mul,Nat.cast_le] at ht
      have hn : batchCost (outputs F) N ≠ N*d := mt (sizes h N).mp hd
      omega
    rw [ha.paid,hb.paid,g.on_price N hg]
    have ht := payment_bound (outputs F) N
    rw [h.maximum,← Nat.cast_mul,Nat.cast_le] at ht
    have hn : payment (outputs F) N ≠ N*d := mt (budgets h N).mp hd
    omega
  intro N hg hd
  unfold defect
  rw [ha.batch,hb.batch,ha.paid,hb.paid,
    (sizes h N).mpr hd,(budgets h N).mpr hd,g.on_batch N hg,g.on_price N hg]
  simp

end Copies

end QGCT.Gap.Cover.Determinants
