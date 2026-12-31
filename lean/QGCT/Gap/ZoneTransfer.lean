module

public import QGCT.Gap.ZoneBounded

/-!
# Transferring a finite family of local inequalities to actual DAG size

Only constraints on states in D have to be supplied. An integer
target L loses no gates on transfer when the confinement accuracy
parameter is at least L.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

theorem maximum_le_cost (T : Pool n) : maximumPrice T ≤ poolCost T := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained T
  rw [← hp,div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast (show p.value T ≤ poolCost T*b from p.value_le T)

theorem Wall.nonnegative (h : Wall D q r) (T : Pool n) : (0:ℝ) ≤ q T := by
  have he := h.legal.mono (Set.empty_subset T)
  rw [h.zero] at he
  exact_mod_cast he

theorem Region.transfer (h : Region D (threshold k t) q) (hp : Feasible (moves D) p)
    (ht : b ≤ t) (hk : b ≤ k) (hl : (b:ℝ) ≤ ratio p T) : b ≤ poolCost T := by
  by_contra! he
  have hc := maximum_le_cost T
  have hs := h.upper (show (0:ℚ) < k by exact_mod_cast (by omega : 0 < k))
    (show (((k:ℚ):ℝ)+1)*maximumPrice T < ((threshold k t:ℚ):ℝ) by
      simpa only [Rat.cast_natCast,Nat.cast_succ] using margin k
        (hc.trans (Nat.cast_le.mpr (he.le.trans ht)))) hp
  rw [Rat.cast_natCast] at hs
  have hu := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
  have hv := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (k:ℝ)+1 by positivity)
  have hr : (k:ℝ) * b ≤ ((k:ℝ)+1) * poolCost T := by
    unfold ratio at hu
    linarith only [hs,hu,hv,h.nonnegative T]
  have hm : k*b ≤ (k+1)*poolCost T := by exact_mod_cast hr
  have hh := Nat.mul_le_mul_left k he
  rw [Nat.mul_succ] at hh
  rw [Nat.add_mul,one_mul] at hm
  omega

theorem Region.circuit (h : Region D (threshold k t) q) (hp : Feasible (moves D) p)
    (ht : b ≤ t) (hk : b ≤ k) (hl : (b:ℝ) ≤ ratio p {f}) :
    b ≤ complexity interpretation (single f) := by
  simpa only [show poolCost {f} = _ from optimalPrice_singleton f] using h.transfer hp ht hk hl

theorem local_test (n b : ℕ) :
    ∃ D : Set (Pool n), Nat.card D ≤ 2^stateBits n b b ∧
      (∀ S ∈ D, (Balance.paid S).card < 2*(threshold b b+1)) ∧
      ∀ (T : Pool n) (p : Pool n → ℚ), Feasible (moves D) p →
        (b:ℝ) ≤ ratio p T → b ≤ poolCost T := by
  obtain ⟨D,q,h⟩ := region n (show 0 < threshold b b by unfold threshold; positivity)
  exact ⟨D,h.card,h.small,fun _ _ hp => h.transfer hp le_rfl le_rfl⟩

theorem local_complete (D : Set (Pool n)) (T : Pool n) :
    ∃ p, Feasible (moves D) p ∧ ratio p T = maximumPrice T := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained T
  exact ⟨score p,fun m hm => score_feasible p hb m (genuine D hm),by
    rw [ratio,score_empty,sub_zero,score_cast,hp]⟩

end QGCT.Gap.Library.Zone
