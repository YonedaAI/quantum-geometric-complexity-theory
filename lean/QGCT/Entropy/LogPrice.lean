module

public import QGCT.Entropy.Decoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A universal bound on the error of a finite reading

Measure a price in units of the conditional radius. Rounding the source
length down, and rounding the code and index lengths up, costs less than
one bit at each step. Only a single code is used in either direction.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset
open Real (logb)

namespace QGCT.Entropy

theorem log_floor (n : ℕ) : logb 2 n ≤ (Nat.log 2 n : ℝ) + 1 := by
  have h := (Nat.lt_floor_add_one (logb (↑(2 : ℕ)) n)).le
  rw [Real.natFloor_logb_natCast, Nat.cast_ofNat] at h
  exact h

theorem ceil_log (n : ℕ) : (Nat.clog 2 n : ℝ) ≤ logb 2 n + 1 := by
  have hh : 0 ≤ logb (↑(2 : ℕ)) n :=
    (Nat.cast_nonneg _).trans (Real.natLog_le_logb n 2)
  have h := (Nat.ceil_lt_add_one hh).le
  rw [Real.natCeil_logb_natCast, Nat.cast_ofNat] at h
  exact h

/-- Pure arithmetic interface between the integral coding bounds and log price. -/
theorem ratio_error {K R m r a c e : ℕ}
    (hK : 0 < K) (hm : 0 < m) (h : K*R = m) (hr : 0 < r)
    (hc : c ≤ r) (he : e ≤ r)
    (hu : a ≤ Nat.clog 2 K * r + c)
    (hl : Nat.log 2 m * r ≤ a + Nat.clog 2 R * r + e + r) :
    |(a : ℝ) / r - logb 2 K| ≤ 4 := by
  have hR : 0 < R := (Nat.mul_pos_iff_of_pos_left hK).mp (h ▸ hm : 0 < K * R)
  have hh : logb 2 K + logb 2 R = logb 2 m := by
    rw [← Real.logb_mul (by positivity) (by positivity), ← Nat.cast_mul, h]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hu' : (a : ℝ) ≤ (Nat.clog 2 K : ℝ) * r + r := by
    exact_mod_cast hu.trans (Nat.add_le_add_left hc _)
  have hl' : (Nat.log 2 m : ℝ) * r ≤ (a : ℝ) + (Nat.clog 2 R : ℝ) * r + r + r := by
    exact_mod_cast hl.trans (Nat.add_le_add_right (Nat.add_le_add_left he _) _)
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hr', div_le_iff₀ hr']
  constructor
  · have hm' : logb 2 K + logb 2 R ≤ (Nat.log 2 m : ℝ) + 1 := hh.le.trans (log_floor m)
    linarith only [hl',mul_le_mul_of_nonneg_right hm' hr'.le,
      mul_le_mul_of_nonneg_right (ceil_log R) hr'.le]
  · linarith only [hu',mul_le_mul_of_nonneg_right (ceil_log K) hr'.le, hr']

variable {n b : ℕ} {p : SubmodPrice n b} {Ω γ I : Type*} {β : I → Type*}
    [Fintype Ω] [Nonempty Ω] [DecidableEq γ] [Fintype I] [∀ i, Fintype (β i)]
    {X : (i : I) → Ω → β i} {s : Set I} {H : Ω → γ}

theorem Reads.approx (h : Reads X s H) (hB : Balanced H)
    (C : Cube p (Nat.log 2 (Fintype.card Ω)))
    (hC : decoderBound β s H * b < C.scale) :
    |(p.gain C.background (collect (observations X (sample Ω ∘ C.read)) s) : ℝ) / C.scale -
      logb 2 (Fintype.card (Set.range H))| ≤ 4 := by
  unfold decoderBound at hC
  rw [Nat.add_mul] at hC
  exact ratio_error (range_pos H) Fintype.card_pos hB.mul (by omega)
    (by omega) (by omega) (h.upper C (sample Ω)) (h.lower C (sample Ω) hB.bound)

end QGCT.Entropy
