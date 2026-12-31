module

public import QGCT.WalshGap.Marginal
public import QGCT.WalshGap.Residual
public import QGCT.WalshGap.Price

/-!
# A quantitative lower bound at the two exceptional real Walsh ranks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset Matrix Cslib QGCT.Walsh QGCT.Factorization

namespace QGCT.WalshGap

variable {d k : ℕ} {P A : Board d} {t B : ℝ}

theorem either_side (hd : Odd d) (hl : 3 ≤ d)
    (he : k = 1 ∨ k+1 = 2^d) (hs : Pᵀ = P) (hi : P * P = P) (hr : P.rank = k)
    (t : ℝ) :
    large (t • (exactMatrix false * P)) t k ∨ large (t • (exactMatrix false * P))ᵀ t k := by
  rcases he with rfl|hc
  · obtain ⟨x,hx,hp⟩ := rank_one hs hi hr
    exact line_choice hd hl hx hp t
  obtain ⟨hs',hi',hr'⟩ := complement hs hi (by omega)
  obtain ⟨x,hx,hp⟩ := rank_one hs' hi' hr'
  exact complement_choice hd hl hc hx hp t

/-- This bound is for every feasible approximant, with no optimality assumption.
It remains positive for a short interval past the ordinary saturation price. -/
theorem quantitative (hd : Odd d) (hl : 3 ≤ d) (he : k = 1 ∨ k+1 = 2^d)
    (hk : 0 < k) (hb : 0 ≤ B) (hr : A.rank ≤ k) (h : Budget A B)
    (ht : t = min (B * Real.sqrt ((2:ℝ)^d) / k) 1) :
    penalty ((2:ℝ)^d) k B t ≤ gap A k t := by
  obtain ⟨P,hs,hi,ha,hp⟩ := project A
  have hlk : P.rank ≤ k := hp.le.trans hr
  have hn : (0:ℝ) < 2^d := by positivity
  rcases hlk.eq_or_lt with heq|hlt
  · rcases either_side hd hl he hs hi heq t with h₁|h₂
    · exact outside (row A) _ hn hb (row_price h) (row_gap h hk ht hs hi ha hlk) h₁
    · exact outside (row Aᵀ) _ hn hb (row_price (transpose_price h))
        (column_gap h hk ht hs hi ha hlk) h₂
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have ht' : 0 ≤ t := by rw [ht]; positivity
  have htB : t * k ≤ B * Real.sqrt ((2:ℝ)^d) :=
    (le_div_iff₀ hkp).mp (ht.le.trans (min_le_left _ _))
  refine (penalty_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hkp.le ht' htB).trans ?_
  refine le_trans ?_ (residual h hk ht hs hi ha)
  have hδ : (P.rank : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
  exact le_add_of_nonneg_of_le (by unfold loss; positivity)
    (le_mul_of_one_le_right (by positivity) (by linarith only [hδ]))

theorem strict (hd : Odd d) (hl : 3 ≤ d) (he : k = 1 ∨ k+1 = 2^d)
    (hk : 0 < k) (hb : 0 < B) (hr : A.rank ≤ k) (h : Budget A B)
    (ht : t = min (B * Real.sqrt ((2:ℝ)^d) / k) 1)
    (hs : B^2 < (k:ℝ)^2 / (2:ℝ)^d + 1 / ((2:ℝ)^d)^3) :
    0 < gap A k t := by
  have hn : (0:ℝ) < 2^d := by positivity
  have hkp : (0:ℝ) < k := by positivity
  have h₁ : (k:ℝ) < Real.sqrt ((k:ℝ)^2 + 1 / ((2:ℝ)^d)^2) :=
    Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))
  have h₂ : B * Real.sqrt ((2:ℝ)^d) < Real.sqrt ((k:ℝ)^2 + 1 / ((2:ℝ)^d)^2) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [mul_pow,Real.sq_sqrt hn.le]
    exact (mul_lt_mul_of_pos_right hs hn).trans_eq (by field_simp)
  apply lt_of_lt_of_le _ (quantitative hd hl he hk hb.le hr h ht)
  unfold penalty
  apply pow_pos
  apply lt_max_of_lt_right
  apply sub_pos.mpr
  rw [ht]
  rcases le_total (B * Real.sqrt ((2:ℝ)^d) / k) 1 with hsmall|hbig
  · rw [min_eq_left hsmall]
    exact (div_mul_cancel₀ _ hkp.ne').symm.trans_lt (mul_lt_mul_of_pos_left h₁ (by positivity))
  · rwa [min_eq_right hbig,one_mul]

end QGCT.WalshGap
