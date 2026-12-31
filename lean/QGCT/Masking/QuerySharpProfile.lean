module

public import QGCT.Masking.QuerySharp
public import QGCT.Masking.QueryWitnessCost

/-!
# A sharp transition in the normalized Gram rank

For the high-readout class of a sparse resolving list, translated
moments produce a full Gram matrix up to nearly half the table length.
At half the length the fraction of dimension remaining can be made
smaller than any fixed inverse power of the table length. This is
a comparison with the full feature space at each budget. Absolute
rank does not decrease with the budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.TensorPricing
open scoped Classical

namespace Coherent.Binary

open Witness

variable {n m t q k c : ℕ} {u : BooleanFunction n} {z : Fin m → BitString n}
    {D : Probe n m}

theorem cloud_high (u : BooleanFunction n) (z : Fin m → BitString n) (t : ℕ) :
    cloud (high (labelled u z) t) = high (labelled u z) t := by
  ext x
  refine ⟨?_,own_cloud⟩
  intro h
  obtain ⟨g,hg,a,rfl⟩ := mem_cloud.mp h
  rw [mem_high,translated]
  exact mem_high.mp hg

theorem CostlyLow.saturated (h : CostlyLow D t c) (hq : 2*c*q ≤ (c-1)*2^n) :
    (matrix (high D t) q).rank = #(masks n q) := by
  apply blocked_full
  rintro x ⟨E,hx,hE⟩
  exact hq.not_gt (h.1 q E ⟨⟨x,hx⟩,fun g hg => hE g (own_cloud (mem_high.mpr hg))⟩)

theorem rank_small (hb : Amplifier.Bounded (boost (k+1) n) u z) (hm : 0 < m)
    (hq : 2^n/2 ≤ q) :
    2^(n*(k+1)) * (matrix (high (labelled u z) (halfOrder n)) q).rank ≤ #(masks n q) := by
  have hh := (high_count hb hm (boost_pos ..) (room k n)).trans (Fingerprint.half_masks n)
  rw [mul_assoc] at hh
  rw [pow_mul]
  apply (Nat.mul_le_mul_left _ (matrix_bound (cloud_high ..) _)).trans
  apply (le_of_mul_le_mul_left hh (by decide : 0 < 2)).trans
  refine card_le_card ?_
  intro S hS
  simp only [masks,mem_filter] at hS ⊢
  exact ⟨hS.1,hS.2.trans hq⟩

theorem saved_bits {P : Type*} [PseudoMetricSpace P] (a b : P)
    (hb : Amplifier.Bounded (boost (k+1) n) u z) (hm : 0 < m)
    (hq : 2^n/2 ≤ q) : Saves a b (high (labelled u z) (halfOrder n)) q (n*(k+1)) :=
  saves_of_rank a b ⟨u,mem_high.mpr (labelled_high u z)⟩ (rank_small hb hm hq)

end Coherent.Binary

end QGCT.Masking
