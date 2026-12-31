module

public import QGCT.Masking.QueryLocalAvailable

/-!
# Counting parity features in the half-cube

Remove one additional bit from the block length used for the full
cube. At and below the lower cutoff, even this restricted count is
large enough to absorb the 2q-bit cost of lifting a mask.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.PlaceGram

open Witness Leading

variable {K P p r s q t : ℕ}

def block (p r : ℕ) := r-(Leading.buffer p r+1)

theorem block_large (h : Interior K p r s) (hk : 8*(P+1) ≤ K) :
    4*(P+1)*(Leading.buffer p r+1) ≤ r ∧ 2*P ≤ block p r := by
  have hl : Leading.buffer p r+1 ≤ 2*Leading.width (p+r) := by
    have := width_pos (p+r)
    have := buffer_le p r
    omega
  have hh : 4*(P+1)*(Leading.buffer p r+1) ≤ r := by
    apply (Nat.mul_le_mul_left _ hl).trans
    apply le_trans _ h.last
    rw [show 4*(P+1)*(2*Leading.width (p+r)) = 8*(P+1)*Leading.width (p+r) by ring]
    exact Nat.mul_le_mul_right _ hk
  exact ⟨hh,by unfold block; apply Nat.le_sub_of_add_le; nlinarith⟩

theorem block_count (h : Interior K p r s) (hk : 8*(P+1) ≤ K)
    (ht : t ≤ quota (2*P+1) p s r) :
    2^(block p r*t) ≤ #(masks (p+r-1) t) := by
  have hp : 0 < 2*P+1 := by omega
  have hu : t ≤ 2^(p+Leading.buffer p r) := ht.trans
    ((quota_limit hp h.band.rpos).trans (broad_capacity h.band.rpos hp h.upper))
  have hl := (block_large h hk).1
  have hb : Leading.buffer p r+1 ≤ r := (Nat.le_mul_of_pos_left _ (by positivity)).trans hl
  apply Table.masks_lower
  apply (Nat.mul_le_mul_left _ hu).trans
  rw [← pow_add,show block p r+(p+Leading.buffer p r) = p+r-1 by unfold block; omega]

theorem block_floor (h : Interior K p r s) (hk : 8*(P+1) ≤ K)
    (hq : q = quota (2*P+1) p s r) :
    P*(p*s) ≤ (P+1)*(block p r*q) := by
  let l := Leading.buffer p r+1
  have hl : 4*(P+1)*l ≤ r := (block_large h hk).1
  have hr : l ≤ r := (Nat.le_mul_of_pos_left _ (by positivity)).trans hl
  have hp := (show 4*(P+1) ≤ K by omega).trans h.kp
  have hs : r ≤ s := by have := h.size; omega
  have hv : r*q ≤ p*s := quota_bound (by omega : 0 < 2*P+1) h.band.rpos hq.le
  have hh : (2*P+1)*(p*s) < (2*P+1+1)*r*(q+1) := by
    rw [hq]
    exact Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.succ_pos _) h.band.rpos)
  change _ ≤ (P+1)*((r-l)*q)
  linarith only [hh,hv,Nat.mul_le_mul_right q hl,Nat.mul_le_mul_right s hp,
    Nat.mul_le_mul_left (4*(P+1)) hs,
    congrArg (fun i => (P+1)*i*q) (Nat.sub_add_cancel hr)]

end Coherent.PlaceGram

end QGCT.Masking
