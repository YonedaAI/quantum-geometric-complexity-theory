module

public import QGCT.Masking.QuerySparseUniform

/-!
# A sufficient precision condition at every initial support size

Write N = 2ⁿ, c=l+1 and S = 2^q. The squared normalized error times
N² max(1,N^l/S) may stay bounded by any constant. Rounding S to a
power of two costs only a constant factor in this criterion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Sparsify

variable {L T K R S Q : ℕ → ℕ} {e : ℕ → ℝ} {d r c l : ℕ}
    {f g : Tables} {a b w : ℝ} {M : Magnitude.Tests}

variable {n q : ℕ} {ε : ℝ}

theorem threshold_iff : threshold n l q ε ≤ a ↔
    (ε*2^n)^2 ≤ a ∧ ε^2*((2:ℝ)^n)^(l+2) ≤ a*2^q := by
  rw [threshold,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : (ε*2^n)^2*((2:ℝ)^n)^l = ε^2*((2:ℝ)^n)^(l+2) := by rw [pow_add]; ring
  by_cases ha : 0 ≤ a
  · rw [mul_min_of_nonneg _ _ ha,le_min_iff,mul_le_mul_iff_left₀ (by positivity),hh]
  have hl : a * min (((2:ℝ)^n)^l) (2^q) < 0 :=
    mul_neg_of_neg_of_pos (lt_of_not_ge ha) (by positivity)
  exact iff_of_false (not_le.mpr (hl.trans_le (by positivity))) fun h => ha ((sq_nonneg _).trans h.1)

theorem positive (ht : Scale T) (he : ∀ᶠ n in atTop, 0 ≤ e n ∧
    threshold n l (Q n) (e n) ≤ a) :
    Cycles.Both (Checks (fun _ => l) T Q e) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (16*16384^2*|a| + 1)
  have hr' : 16*16384^2*a < (r:ℝ) := by linarith only [hr,le_abs_self a]
  have hp : 0 < r := by
    exact_mod_cast (show (0:ℝ) < r by linarith only [hr,abs_nonneg a])
  obtain ⟨hl,hk,hw⟩ := fixed_capacity ht (show 0 < 2*r by positivity) l
  rw [Cycles.both_iff]
  intro f g hfg
  apply comparable hl hk
  · filter_upwards [hfg,he,hw] with n hn hu hR
    exact Agrees.uniform hn hu.1 (by omega) (Nat.mul_div_le ..) hu.2 hr'
  filter_upwards [hfg,he,hw] with n hn hu hR
  exact Agrees.uniform (Agrees.symm hn) hu.1 (by omega) (Nat.mul_div_le ..) hu.2 hr'

def Geometric (Q : ℕ → ℕ) (a : ℝ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
    a^n ≤ C*2^(Q n) ∧ (2:ℝ)^(Q n) ≤ C*a^n

def bits (a : ℝ) (n : ℕ) := Nat.log 2 ⌊a^n⌋₊

theorem geometric_bits (ha : 1 ≤ a) : Geometric (bits a) a := by
  refine ⟨2,by norm_num,Eventually.of_forall fun n => ?_⟩
  have hp : 1 ≤ ⌊a^n⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_pow₀ (n := n) ha))
  have hl := Nat.pow_log_le_self 2 (by omega : ⌊a^n⌋₊ ≠ 0)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊a^n⌋₊
  rw [pow_succ,mul_comm] at hu
  constructor
  · exact (Nat.lt_of_floor_lt hu).le.trans_eq (by push_cast; rfl)
  exact (show (2:ℝ)^(bits a n) ≤ ⌊a^n⌋₊ by exact_mod_cast hl).trans
    ((Nat.floor_le (by positivity)).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

theorem Geometric.sufficient (hq : Geometric Q a) (ht : Scale T)
    (hb : 2 ≤ b) (hw : 2^(l+2) ≤ a*b^2) :
    Cycles.Both (Checks (fun _ => l) T Q (fun n => 1/b^n)) := by
  obtain ⟨C,hC,hq⟩ := hq
  apply positive (a := C) ht
  filter_upwards [hq] with n hn
  refine ⟨by positivity,threshold_iff.mpr ⟨?_,?_⟩⟩
  · apply le_trans _ hC
    rw [one_div,inv_mul_eq_div]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (by norm_num) hb _))
  rw [one_div,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity),
    ← pow_mul (2:ℝ),mul_comm n,pow_mul,← pow_mul b,mul_comm n,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hw n).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hn.1 (by positivity))

end Coherent.Sparsify

end QGCT.Masking
