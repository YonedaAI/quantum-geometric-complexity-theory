module

public import QGCT.Gap.ZoneRound

/-!
# Uniform precision independent of input length

Every unit-budget real price admits one integral price that
retains a k/(k+1) fraction of every score up to a prescribed cap
b. The integer gate budget is 4 b k (k+1). The largest value is
4 b² k². These estimates apply simultaneously to every pool.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Round

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Balance
open LinearRank (Rank GateBound)

variable {p : Rank (BooleanFunction n)} {M L : ℕ}

def span (b k : ℕ) := 2*b*k

def scale (b k : ℕ) := 4*b*k^2

def budget (b k : ℕ) := scale b k + 2*span b k

def level (b k : ℕ) := (span b k)^2

theorem budget_eq (b k : ℕ) : budget b k = 4*b*k*(k+1) := by
  unfold budget scale span
  ring

theorem level_eq (b k : ℕ) : level b k = scale b k*b := by
  unfold level scale span
  ring

theorem scale_eq (b k : ℕ) : scale b k*(k+1) = budget b k*k := by
  rw [budget_eq]
  unfold scale
  ring

theorem positive (hb : 0 < b) (hk : 0 < k) : 0 < budget b k := by
  rw [budget_eq]; positivity

def rounded (g : GateBound p 1) (h : p.value (inputs n) = 0) (b k : ℕ) :
    SubmodPrice n (budget b k) := price g h (span b k) (scale b k)

theorem bounded (g : GateBound p 1) (h : p.value (inputs n) = 0) (b k : ℕ) (S : Pool n) :
    (rounded g h b k).value S ≤ level b k := cap g h _ _ _

theorem retain (g : GateBound p 1) (h : p.value (inputs n) = 0) (b k : ℕ) (S : Pool n) :
    (scale b k:ℝ)*min (b:ℝ) (p.value S) ≤ (rounded g h b k).value S := by
  have he : (span b k:ℝ)^2 = scale b k*(b:ℝ) := by
    exact_mod_cast (show (span b k)^2 = _ from level_eq b k)
  have hl := lower g h (span b k) (scale b k) S
  rw [he,← mul_min_of_nonneg _ _ (Nat.cast_nonneg _)] at hl
  exact hl

theorem full (g : GateBound p 1) (h : p.value (inputs n) = 0) (k : ℕ)
    (ht : (b:ℝ) ≤ p.value T) : (rounded g h b k).value T = level b k := by
  apply le_antisymm (bounded _ _ _ _ _)
  rw [level_eq]
  have hr := retain g h b k T
  rw [min_eq_left ht] at hr
  exact_mod_cast hr

theorem accuracy (g : GateBound p 1) (h : p.value (inputs n) = 0)
    (hb : 0 < b) (hk : 0 < k) (S : Pool n) :
    (k:ℝ)/(k+1) * min (b:ℝ) (p.value S) ≤
      ((rounded g h b k).value S:ℝ)/budget b k := by
  have he : (scale b k:ℝ)*(k+1) = budget b k*(k:ℝ) := by exact_mod_cast scale_eq b k
  apply (le_div_iff₀ (Nat.cast_pos.mpr (positive hb hk))).mpr
  apply le_trans _ (retain g h b k S)
  have hu : (k:ℝ)/(k+1) * budget b k = scale b k := by
    rw [div_mul_eq_mul_div,mul_comm,div_eq_iff (by positivity)]
    exact he.symm
  rw [mul_right_comm,hu]

theorem precision (g : GateBound p 1) (h : p.value (inputs n) = 0)
    (hb : 0 < b) (hk : 0 < k) :
    ∃ P : SubmodPrice n (4*b*k*(k+1)), ∀ S : Pool n,
      P.value S ≤ (2*b*k)^2 ∧
      (k:ℝ)/(k+1) * min (b:ℝ) (p.value S) ≤ (P.value S:ℝ)/(4*b*k*(k+1)) := by
  have he : (4:ℝ)*b*k*(k+1) = budget b k := by rw [budget_eq]; push_cast; rfl
  rw [← budget_eq]
  refine ⟨rounded g h b k,fun S => ⟨bounded g h b k S,?_⟩⟩
  rw [he]
  exact accuracy g h hb hk S

theorem attained (ht : (b:ℝ) ≤ maximumPrice T) (k : ℕ) :
    ∃ P : SubmodPrice n (budget b k), (∀ S, P.value S ≤ level b k) ∧ P.value T = level b k := by
  obtain ⟨p,h,g,he⟩ := (greatest_real_score T).1
  rw [← he] at ht
  exact ⟨rounded g h b k,bounded _ _ _ _,full g h k ht⟩

theorem cost (hb : 0 < b) (hk : b ≤ k) (P : SubmodPrice n (budget b k))
    (ht : P.value T = level b k) : b ≤ poolCost T := by
  have hh := P.value_le T
  change P.value T ≤ poolCost T * budget b k at hh
  rw [ht,level_eq,mul_comm] at hh
  have hu := Nat.mul_le_mul_right (k+1) hh
  rw [Nat.mul_assoc,scale_eq] at hu
  have hg : b*k ≤ poolCost T*(k+1) := by
    apply Nat.le_of_mul_le_mul_right _ (positive hb (hb.trans_le hk))
    linarith only [hu]
  by_contra! hl
  have hm := Nat.mul_le_mul_right k hl
  rw [Nat.succ_mul] at hm
  rw [Nat.mul_succ] at hg
  omega

end QGCT.Gap.Library.Round
