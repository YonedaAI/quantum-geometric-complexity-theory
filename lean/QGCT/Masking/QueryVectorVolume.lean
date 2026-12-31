module

public import QGCT.Masking.QueryVectorPacking
public import QGCT.Transfer.Packing

/-!
# A Hamming volume estimate retaining the dependence on the edit density
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

variable {r : ℕ} {φ : BitString j → BitString n}
    {L : Set (BooleanFunction j)} {π : BooleanFunction j} {U : Payload j}
    {T : BitString d → Payload j} {J : Encoder n j}

theorem volume {N : ℕ} (hr : r≤N) (hp : N≤2^p*r) :
    (∑ t ∈ range (r+1), N.choose t) ≤ 2^((p+2)*r) := by
  let z : ℝ := 1/((2^p:ℕ):ℝ)
  have hz : 0<z := by unfold z; positivity
  have ho : z≤1 := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (Nat.one_le_cast.mpr (show 0<2^p by positivity))).trans_eq (by norm_num)
  have hh : z^r * (∑ t ∈ range (r+1), (N.choose t:ℝ)) ≤ (z+1)^N := by
    rw [mul_sum,add_pow]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ hr)) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro t ht
    rw [one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hz.le ho (Nat.le_of_lt_succ (mem_range.mp ht))) (by positivity)
  have hv := (hh.trans (pow_le_pow_right₀ (by linarith : 1≤z+1) hp)).trans
    (QGCT.Packing.power_estimate (q:=2^p) (by positivity) r)
  rw [show z = 1/(2:ℝ)^p by simp [z],div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity),
    ← pow_mul,← pow_add,← add_mul] at hv
  exact_mod_cast hv

theorem small_ball (g : BooleanFunction j) (hr : r≤2^j) (hp : 2^j≤2^p*r) :
    #(neighborhood g r) ≤ 2^((p+2)*r) := by
  apply card_biUnion_le.trans
  simpa only [sphere_card] using volume hr hp

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
