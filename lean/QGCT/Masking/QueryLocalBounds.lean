module

public import QGCT.Masking.QueryLocalHalfRank

/-!
# From partial saturation to logarithmic prices

Two lower estimates are useful. The rank is either within 2^j of
full rank with j cheap on its logarithmic scale, or already large
relative to the circuit description length.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.TensorPricing
open scoped Classical

namespace Coherent.PlaceGram

open Witness Fingerprint Leading

variable {P n q m d t s : ℕ} {X : Type*} [PseudoMetricSpace X]

structure Bounds (P m d t : ℕ) : Prop where
  width : t ≤ d
  upper : ∃ j, P*j ≤ (P+1)*m ∧ t ≤ 2^j
  lower : (∃ j, 2^(P*j) ≤ t ∧ d ≤ 2^j*t) ∨ (∃ j, P*m ≤ (P+1)*j ∧ 2^j ≤ t)

theorem Bounds.pos (h : Bounds P m d t) : 0 < t := by
  rcases h.lower with ⟨j,hj,_⟩|⟨j,_,hj⟩ <;> exact lt_of_lt_of_le (by positivity) hj

theorem Bounds.power (h : Bounds P m d t) (hd : 2^m ≤ d) :
    2^(P*m) ≤ t^(P+1) := by
  rcases h.lower with ⟨j,hj,he⟩|⟨j,hj,he⟩
  · rw [mul_comm P,pow_mul]
    apply (Nat.pow_le_pow_left (hd.trans he) _).trans
    rw [mul_pow,← pow_mul,mul_comm j,pow_succ']
    exact Nat.mul_le_mul_right _ hj
  apply le_trans _ (Nat.pow_le_pow_left he _)
  rw [← pow_mul,mul_comm j]
  exact Nat.pow_le_pow_right (by decide) hj

theorem Bounds.atoms (h : Bounds (2*P+1) m d t)
    (hd : 2^m ≤ d) (hm : 2*(P+1)*s ≤ m) {z : ℕ} (ht : t ≤ z*2^s) :
    2^(P*m) ≤ z^(P+1) := by
  have hh := (h.power hd).trans (Nat.pow_le_pow_left ht _)
  rw [mul_pow,← pow_mul] at hh
  by_contra! hl
  have ht := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
  rw [← pow_mul,← pow_mul,show (P+1)*2 = 2*P+1+1 by omega] at ht
  have hu := Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < 2^(s*(2*P+1+1)))
  rw [← pow_add] at hu
  exact hu.not_ge ((Nat.pow_le_pow_right (by decide) (by linarith only [hm])).trans hh)

theorem Bounds.logs (h : Bounds P m d t) (W : ℕ → ℝ)
    (hw : ∀ {x y}, 0 < x → x ≤ y → W x ≤ W y) (hp : ∀ j : ℕ, W (2^j) = j)
    (hm : ∀ j x : ℕ, 0 < x → W (2^j*x) = j + W x) :
    Relative P (W t) (min (W d) m) := by
  have ht : 0 ≤ W t := by
    simpa using (hp 0).symm.trans_le (hw (by decide : 0 < 2^0) (show 1 ≤ t from h.pos))
  have hc := hw h.pos h.width
  constructor
  · rcases h.lower with ⟨j,hj,he⟩|⟨j,hj,he⟩
    · have ha := (hp (P*j)).symm.trans_le (hw (by positivity) hj)
      rw [Nat.cast_mul] at ha
      have hb := (hw (h.pos.trans_le h.width) he).trans_eq (hm j t h.pos)
      apply (mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg P)).trans
      linarith only [ha,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg P)]
    have ha : (P:ℝ)*m ≤ (P+1)*j := by exact_mod_cast hj
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) (Nat.cast_nonneg P)).trans
      (ha.trans (mul_le_mul_of_nonneg_left ((hp j).symm.trans_le (hw (by positivity) he))
        (by positivity)))
  obtain ⟨j,hj,hh⟩ := h.upper
  have ha : (P:ℝ)*j ≤ (P+1)*m := by exact_mod_cast hj
  rcases le_total (W d) (m:ℝ) with hd|hd
  · rw [min_eq_left hd]
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg P)).trans (by linarith only [ht,hc])
  rw [min_eq_right hd]
  exact (mul_le_mul_of_nonneg_left ((hw h.pos hh).trans_eq (hp j)) (Nat.cast_nonneg P)).trans ha

theorem Bounds.prices {I : Type*} [Fintype I] {A : Matrix I I ℂ}
    (h : Bounds P m d A.rank) (a b : X) :
    Relative P (sInf (networkPrices a b A)) (dist a b * min (bits d) m) ∧
    Relative P (sInf (binaryNetworkPrices a b A)) (dist a b * min (Nat.clog 2 d:ℝ) m) := by
  have hl := h.logs bits bits_mono (by simp) (fun j x hx => by rw [bits_mul (by positivity) hx]; simp)
  have hh := h.logs (fun j => Nat.clog 2 j) (fun _ he => Nat.cast_le.mpr (Nat.clog_mono_right 2 he))
    (fun j => by rw [Nat.clog_pow _ _ (by decide)]) (fun j x hx => by
      rw [clog_shift hx,Nat.cast_add,add_comm])
  rw [(optimal_networkPrice ..).csInf_eq,(optimal_binaryNetworkPrice ..).csInf_eq,twoSitePrice]
  exact ⟨hl.scale dist_nonneg,hh.scale dist_nonneg⟩

end Coherent.PlaceGram

end QGCT.Masking
