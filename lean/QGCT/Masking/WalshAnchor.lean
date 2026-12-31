module

public import QGCT.Masking.WalshSampling

/-!
# One family of anchors for all small Walsh supports

At most 2^n+1 lists of length b(n+1) suffice. For every set of at
most b frequencies one list spans the entire space of restricted
Walsh rows. Neither the functions nor their supports enter the
choice of lists.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions

variable {n b : ℕ}

def missed (b : ℕ) (S : Pool n) : Finset (Fin (b*(n+1)) → BitString n) :=
  univ.filter fun z => S.card ≤ b ∧ 0 < missing S z

theorem missed_half (S : Pool n) (hb : 0 < b) :
    2*(missed b S).card ≤ Fintype.card (Fin (b*(n+1)) → BitString n) := by
  by_cases hs : S.card ≤ b
  · let L := b*(n+1)
    have h₁ : (missed b S).card ≤ ∑ z : Fin L → BitString n, missing S z := by
      apply le_trans (b := ∑ z ∈ missed b S, missing S z)
      · simpa using sum_le_sum (s := missed b S) (f := fun _ => 1) (g := missing S)
          (fun _ hz => (mem_filter.mp hz).2.2)
      exact sum_le_sum_of_subset (subset_univ _)
    have h₂ : 2 * rowRank S * (b-1)^L ≤ b^L := by
      have hr : rowRank S ≤ 2^n := (rank_le S).trans (by simpa [BitString] using card_le_univ S)
      have he : 2*(b-1)^b ≤ b^b := miss_half (b := 1) (by omega) hb (by simp)
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr)).trans
      unfold L
      rw [← pow_succ',pow_mul,pow_mul b,← mul_pow]
      exact Nat.pow_le_pow_left he _
    have hm := missing_sum hb ((rank_le S).trans hs) L
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb L)
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left _ h₁).trans hm)).trans
    rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card (BitString n) = 2^n by simp [BitString]]
    calc
      _ = 2 * rowRank S * (b-1)^L * (2^n)^L := by rw [mul_pow];ring
      _ ≤ _ := Nat.mul_le_mul_right _ h₂
  simp [missed,hs]

theorem walsh_anchors (n : ℕ) (hb : 0 < b) :
    ∃ F : Family n, F.card ≤ 2^n+1 ∧
      (∀ U ∈ F, U.card ≤ b*(n+1)) ∧
      ∀ S : Pool n, S.card ≤ b → ∃ U ∈ F, ∃ z : Fin (b*(n+1)) → BitString n,
        (∀ i, z i ∈ U) ∧ sampled S z = rowSpace S := by
  have hh : Fintype.card (Pool n) < 2^(2^n+1) := by
    simp [Pool,BitString]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨p,hp⟩ := half_cover (missed b) (fun S => missed_half S hb) hh
  let anchor (j : Fin (2^n+1)) := univ.image (p j)
  refine ⟨univ.image anchor,card_image_le.trans (by simp),?_,fun S hs => ?_⟩
  · intro U hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact card_image_le.trans (by simp)
  obtain ⟨j,hj⟩ := hp S
  refine ⟨_,mem_image_of_mem _ (mem_univ j),p j,fun i => mem_image_of_mem _ (mem_univ i),?_⟩
  apply (missing_zero _ _).mp
  exact Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,hs,h⟩)

end Positions

end QGCT.Masking
