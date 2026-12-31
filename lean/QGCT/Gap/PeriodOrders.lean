module

public import QGCT.Gap.PeriodReversal

/-!
# An exponential comparison window is necessary

An arbitrarily long initial advantage in both objectives
can reverse with a linear margin, even with matched arity
and exactly equal integral asymptotic price.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

namespace Copies

variable {r d k a e : ℕ} {G : Family m} {A B : Family a}

theorem Reverses.ordinary (h : Reverses A B r) :
    poolCost (outputs B) + 2*r ≤ poolCost (outputs A) ∧
      payment (outputs A) 1 + 2*r ≤ payment (outputs B) 1 := by
  have he := h.early 1 Nat.one_pos (Nat.two_pow_pos _)
  exact ⟨by simpa only [batchCost_one] using he.batch,he.price⟩

theorem Reverses.often_late (h : Reverses A B r) (T : ℕ) :
    ∃ N > T, Worse B A (2*r) N := by
  let k := 16*(1024*r)+1
  refine ⟨2^(k+T),Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
    (show T ≤ k+T by omega)),h.late _ (Nat.pow_dvd_pow _ (by unfold k; omega)) ?_⟩
  exact fun he => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow he)

theorem Reverses.often_early (h : Reverses A B r) (T : ℕ) :
    ∃ N > T, Worse A B 2 N := by
  have ht : T < 3^(T+1) := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) T).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  refine ⟨3^(T+1),ht,h.again _ (dvd_pow_self _ (Nat.succ_ne_zero T)) ?_⟩
  intro he
  have h₂ : 2 ∣ 3^(T+1) := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) he
  exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h₂)

theorem width (r : ℕ) : TwoSided.Dim r r = 384*r+32 := by
  unfold TwoSided.Dim Separate.Chain.Size Separate.Lists.Dyadic.Size
    Separate.Lists.Dyadic.Twist.Steps
  ring

theorem exponential (hr : 0 < r) :
    ∃ (A B : Family (3000000*r)) (p : ℕ), A.card = B.card ∧ A.card ≤ 1400000*r ∧
      p ≤ 2000000*r ∧ maximumPrice (outputs A) = p ∧ maximumPrice (outputs B) = p ∧
      Reverses A B r := by
  have hx : 0 < 1024*r := Nat.mul_pos (by decide) hr
  obtain ⟨F,d,h⟩ := TwoSided.independent hx hx
  obtain ⟨G,e,g⟩ := anchors r
  have hf := h.count
  have hg := g.count
  have hd := h.rate
  have he := g.rate
  have hn : F.Nonempty := by
    by_contra! hu
    have hs := h.primal 0 1 Nat.one_pos (Nat.two_pow_pos _)
    rw [Polarity.reserve_original,hu,empty_batch] at hs
    omega
  have hm : G.Nonempty := by
    by_contra! hu
    have hs := g.off_batch 1 (by decide)
    rw [hu,empty_batch] at hs
    omega
  obtain ⟨h₁,h₂⟩ := price_range hn h.maximum
  obtain ⟨h₃,h₄⟩ := price_range hm g.maximum
  have hw : (TwoSided.Dim (1024*r) (1024*r)+(2*e-G.card))*2 ≤ 3000000*r := by
    rw [width]
    omega
  have hv : (457*r+(2*d-F.card))*2 ≤ 3000000*r := by omega
  obtain ⟨A,ha⟩ := adjust F h₃ h₄ hw
  obtain ⟨B,hb⟩ := adjust G h₁ h₂ hv
  refine ⟨A,B,2*(d+e),?_,?_,by omega,?_,?_,reversal h g ha hb⟩
  · rw [ha.count,hb.count,add_comm F.card]
  · rw [ha.count]
    omega
  · rw [ha.maximum,h.maximum]
    push_cast
    ring
  rw [hb.maximum,g.maximum]
  push_cast
  ring

end Copies

end QGCT.Gap.Cover.Determinants
