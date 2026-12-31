module

public import QGCT.Masking.QueryWitnessProfile

/-!
# How a rank bound saves whole bits

Compare each Gram matrix to a full-rank operator on the same parity
feature space. A deficit by a power of two saves the same number of
bits even with binary links. Both prices are attained on finite
graphs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.TensorPricing
open scoped Classical

namespace Coherent.Witness

variable {P : Type*} [PseudoMetricSpace P] (a b : P)
    {n q c r : ℕ} {F : Finset (BooleanFunction n)}

theorem clog_shift (hr : 0 < r) (c : ℕ) :
    Nat.clog 2 (2 ^ c * r) = Nat.clog 2 r + c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,← ih]
    simpa [Context.bits] using Context.bits_scaled (by positivity : 0 < 2^c*r) (by decide : 0 < 1)

/-- Real log and integer bit prices both measured against full rank. -/
def Saves (F : Finset (BooleanFunction n)) (q c : ℕ) : Prop :=
  sInf (networkPrices a b (matrix F q)) + dist a b * c ≤ dist a b * bits #(masks n q) ∧
  sInf (binaryNetworkPrices a b (matrix F q)) + dist a b * c ≤
    dist a b * Nat.clog 2 #(masks n q)

theorem saves_of_rank (hF : F.Nonempty)
    (h : 2 ^ c * (matrix F q).rank ≤ #(masks n q)) : Saves a b F q c := by
  have hr : 0 < (matrix F q).rank := gram_pos q hF
  unfold Saves
  rw [(optimal_networkPrice ..).csInf_eq,(optimal_binaryNetworkPrice ..).csInf_eq,
    twoSitePrice,← mul_add,← mul_add]
  constructor
  · apply mul_le_mul_of_nonneg_left _ dist_nonneg
    have hu := bits_mono (by positivity) h
    rwa [bits_mul (by positivity) hr,bits_pow,bits_two,mul_one,add_comm] at hu
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  have hu := Nat.clog_mono_right 2 h
  rw [clog_shift hr] at hu
  exact_mod_cast hu

theorem full_cost (h : (matrix F q).rank = #(masks n q)) :
    sInf (networkPrices a b (matrix F q)) = dist a b * bits #(masks n q) ∧
    sInf (binaryNetworkPrices a b (matrix F q)) = dist a b * Nat.clog 2 #(masks n q) := by
  rw [(optimal_networkPrice ..).csInf_eq,(optimal_binaryNetworkPrice ..).csInf_eq,
    twoSitePrice,h]
  exact ⟨rfl,rfl⟩

end Coherent.Witness

end QGCT.Masking
