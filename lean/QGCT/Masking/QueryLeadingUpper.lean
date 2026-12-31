module

public import QGCT.Masking.QueryLeadingLower

/-!
# A resolution experiment at the upper cutoff

Selecting one coordinate from each of q disjoint blocks yields
2^((r-l)q) distinct parity features. A surplus s over the improved
circuit description length gives mean loss at most 2^(-s).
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

variable {D P p r s l q : ℕ} {X : Type*} [PseudoMetricSpace X] {a b : X}

theorem surplus (hP : 0 < P) (hr : 0 < r) (hl : l ≤ r)
    (hq : q = limit P p s r) (hb : P*r + P*l*q + 15*P*s ≤ p*s) :
    (p+15)*s ≤ (r-l)*q := by
  have hh : (P+1)*(p*s) < P*r*(q+1) := by
    rw [hq]
    exact Nat.lt_mul_div_succ _ (Nat.mul_pos hP hr)
  apply Nat.le_of_mul_le_mul_left _ hP
  linarith only [hh,hb,congrArg (fun i => P*i*q) (Nat.sub_add_cancel hl)]

theorem resolution (hab : 0 < dist a b)
    (hn : p+r+1 ≤ s) (hs : 2^p ≤ s) (hu : s < 2^(p+1))
    (hl : l ≤ r) (hq : q ≤ 2^(p+l)) (hb : (p+15)*s ≤ (r-l)*q) :
    Table.Resolving a b (Table.circuits (p+r) s) q s := by
  let F := Table.circuits (p+r) s
  have hm : (matrix F q).rank ≤ #(cloud F) := by
    rw [matrix_rank]
    exact (finrank_range_le_card (R := ℂ) (fun f : cloud F => column q f.val)).trans_eq
      (Fintype.card_coe _)
  have hk : 2^(r-l)*q ≤ 2^(p+r) := by
    apply (Nat.mul_le_mul_left _ hq).trans
    rw [← pow_add,show r-l+(p+l) = p+r by omega]
  apply Table.resolving hab (Table.nonempty_classes (.inr (by omega))).1
  apply (Nat.mul_le_mul_left _ (hm.trans (count hn hs hu))).trans
  rw [← pow_add,show s+(p+14)*s = (p+15)*s by ring]
  exact (Nat.pow_le_pow_right (by decide) hb).trans (Table.masks_lower hk)

theorem upper (hab : 0 < dist a b) (hD : 0 < D) (hP : 0 < P) :
    ∀ᶠ p in atTop, ∀ r s, Band D p r s →
      Table.Resolving a b (Table.circuits (p+r) s) (limit P p s r) s := by
  let l := D+2
  filter_upwards [band_room hD 0,eventually_ge_atTop (l*D),
    eventually_ge_atTop (P*(D+l*(2*D)+15))] with p hn hl hp
  intro r s b
  have hr : l ≤ r := Nat.le_of_mul_le_mul_right
    ((hl.trans b.left).trans_eq (mul_comm ..)) hD
  have hq := limit_bound hP b
  apply resolution hab (hn _ _ b).1 b.lower b.upper hr (hq.trans (capacity b))
  apply surplus hP b.rpos hr rfl
  have hv := b.right.trans (Nat.mul_le_mul_left _ b.ps.le)
  linarith only [Nat.mul_le_mul_left P hv,Nat.mul_le_mul_left (P*l) hq,
    Nat.mul_le_mul_right s hp]

end Coherent.Leading

end QGCT.Masking
