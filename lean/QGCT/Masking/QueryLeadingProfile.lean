module

public import QGCT.Masking.QueryLeadingRank

/-!
# The circuit Gram rank to logarithmic relative precision

At every order q, its logarithm is asymptotic to the lesser of
the logarithm of the feature dimension and s floor(log₂ s).
The estimates apply to real logs and rounded-up whole bits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

open Witness

variable {K P n p r s q t d m : ℕ}

structure RankBounds (P m d t : ℕ) : Prop where
  pos : 0 < t
  width : t ≤ d
  upper : ∃ j, P*j ≤ (P+1)*m ∧ t ≤ 2^j
  lower : t = d ∨ ∃ j, P*m ≤ (P+1)*j ∧ 2^j ≤ t

def Relative (P : ℕ) (x y : ℝ) := P*y ≤ (P+1)*x ∧ P*x ≤ (P+1)*y

theorem Relative.scale {x y a : ℝ} (h : Relative P x y) (ha : 0 ≤ a) :
    Relative P (a*x) (a*y) := by
  unfold Relative at *
  rw [mul_left_comm (P:ℝ) a,mul_left_comm (P:ℝ) a,mul_left_comm ((P:ℝ)+1) a,
    mul_left_comm ((P:ℝ)+1) a]
  exact ⟨mul_le_mul_of_nonneg_left h.1 ha,mul_le_mul_of_nonneg_left h.2 ha⟩

theorem RankBounds.powers (h : RankBounds P m d t) :
    (min d (2^m))^P ≤ t^(P+1) ∧ t^P ≤ (min d (2^m))^(P+1) := by
  have ht := Nat.pow_le_pow_right h.pos (Nat.le_succ P)
  constructor
  · rcases h.lower with he|⟨j,hj,hh⟩
    · exact (Nat.pow_le_pow_left ((min_le_left ..).trans_eq he.symm) _).trans ht
    apply (Nat.pow_le_pow_left (min_le_right ..) _).trans
    apply le_trans _ (Nat.pow_le_pow_left hh _)
    rw [← pow_mul,← pow_mul,mul_comm m,mul_comm j]
    exact Nat.pow_le_pow_right (by decide) hj
  rcases le_total d (2^m) with hd|hd
  · rw [min_eq_left hd]
    exact ht.trans (Nat.pow_le_pow_left h.width _)
  obtain ⟨j,hj,hh⟩ := h.upper
  rw [min_eq_right hd]
  apply (Nat.pow_le_pow_left hh _).trans
  rw [← pow_mul,← pow_mul,mul_comm m,mul_comm j]
  exact Nat.pow_le_pow_right (by decide) hj

theorem RankBounds.logs (h : RankBounds P m d t) (W : ℕ → ℝ)
    (hw : ∀ {x y}, 0 < x → x ≤ y → W x ≤ W y) (hp : ∀ j : ℕ, W (2^j) = j) :
    Relative P (W t) (min (W d) m) := by
  have ht : 0 ≤ W t := by
    simpa using (hp 0).symm.trans_le (hw (by decide : 0 < 2^0) (show 1 ≤ t from h.pos))
  have hc := hw h.pos h.width
  constructor
  · rcases h.lower with he|⟨j,hj,hh⟩
    · apply (mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg P)).trans
      rw [← he]
      linarith only [ht]
    have ha : (P:ℝ)*m ≤ (P+1)*j := by exact_mod_cast hj
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) (Nat.cast_nonneg P)).trans
      (ha.trans (mul_le_mul_of_nonneg_left ((hp j).symm.trans_le (hw (by positivity) hh))
        (by positivity)))
  obtain ⟨j,hj,hh⟩ := h.upper
  have ha : (P:ℝ)*j ≤ (P+1)*m := by exact_mod_cast hj
  rcases le_total (W d) (m:ℝ) with hd|hd
  · rw [min_eq_left hd]
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg P)).trans (by linarith only [ht,hc])
  rw [min_eq_right hd]
  exact (mul_le_mul_of_nonneg_left ((hw h.pos hh).trans_eq (hp j)) (Nat.cast_nonneg P)).trans ha

theorem Interior.profile (h : Interior K p r s) (hk : 14*(P+1) ≤ K)
    (hl : Sparse (p+r) s (quota (2*P+1) p s r)) (q : ℕ) :
    RankBounds P (p*s) #(masks (p+r) q) (matrix (Table.circuits (p+r) s) q).rank := by
  let F := Table.circuits (p+r) s
  have hn : p+r+1 ≤ s := by have := h.size; omega
  have hm : (matrix F q).rank ≤ #(cloud F) := by
    rw [matrix_rank]
    exact (finrank_range_le_card (R := ℂ) (fun f : cloud F => column q f.val)).trans_eq
      (Fintype.card_coe _)
  refine ⟨gram_pos q (Table.nonempty_classes (.inr (by omega))).1,
    ((matrix F q).rank_le_card_width.trans_eq (Fintype.card_coe _)),
    ⟨(p+14)*s,?_,hm.trans (count hn h.lower h.upper)⟩,
    h.lower_rank (by omega) hl q F Subset.rfl⟩
  linarith only [Nat.mul_le_mul_right s (hk.trans h.kp),Nat.zero_le s]

end Coherent.Leading

end QGCT.Masking
