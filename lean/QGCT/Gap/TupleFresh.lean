module

public import QGCT.Gap.TupleFast
public import QGCT.Gap.TupleOrder
public import QGCT.Gap.LiftPool

/-!
# Charging the scalar decoder to the simultaneous outputs

When all labelled functions are distinct non-inputs, a linear
charge for them is already unavoidable. This observation applies
to both the real price and every finite exchange budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


open Balance (paid mem_paid)
open Slices.Lift (countPrice)

variable {c t : ℕ} {v : Table n d} {f : BooleanFunction m}

def Fresh (v : Table n d) : Prop := (paid (Set.range v)).card = 2^d

theorem fresh_of_injective (hv : Function.Injective v) (hx : ∀ i, v i ∉ inputs n) :
    Fresh v := by
  have he : paid (Set.range v) = (Set.range v).toFinset := by
    ext f
    rw [mem_paid,Set.mem_toFinset]
    refine ⟨fun h => h.1,?_⟩
    rintro ⟨i,rfl⟩
    exact ⟨⟨i,rfl⟩,hx i⟩
  rw [Fresh,he,← Set.ncard_eq_toFinset_card',Set.ncard_range_of_injective hv,
    Nat.card_eq_fintype_card,rows]

theorem Fresh.price (h : Fresh v) : (2:ℝ)^d ≤ maximumPrice (Set.range v) := by
  have hp := price_le_maximum (countPrice n) Nat.one_pos (Set.range v)
  unfold Fresh at h
  simpa [countPrice,h] using hp

theorem Fresh.batch (h : Fresh v) (N : ℕ) : N*2^d ≤ batchCost (Set.range v) N := by
  have hp := price_le_batch (countPrice n) Nat.one_pos (Set.range v) N
  unfold Fresh at h
  simpa [countPrice,h] using hp

theorem Fresh.uniform (h : Fresh v) (hv : Presents v f) :
    maximumPrice {f} ≤ 4*maximumPrice (Set.range v) ∧
    ∀ N, batchCost {f} N ≤ 4*batchCost (Set.range v) N := by
  refine ⟨hv.uniform.1.trans (by linarith only [h.price]),fun N => ?_⟩
  apply (hv.uniform.2.1 N).trans
  linarith only [h.batch N]

theorem Fresh.scaled (h : Fresh v) (hv : Presents v f)
    (hb : Budget d t) (ht : c*t ≤ (2*c+1)*2^d) :
    (c:ℝ)*maximumPrice {f} ≤ (3*c+1:ℝ)*maximumPrice (Set.range v) ∧
    ∀ N, c*batchCost {f} N ≤ (3*c+1)*batchCost (Set.range v) N := by
  obtain ⟨hp,hq,_⟩ := hv.charge hb
  constructor
  · have hu : (c:ℝ)*t ≤ (2*c+1:ℝ)*2^d := by exact_mod_cast ht
    linarith only [hu,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg c),
      mul_le_mul_of_nonneg_left h.price (by positivity : 0 ≤ (2*c+1:ℝ))]
  intro N
  linarith only [Nat.mul_le_mul_left N ht,Nat.mul_le_mul_left c (hq N),
    Nat.mul_le_mul_left (2*c+1) (h.batch N)]

end QGCT.Gap.Tuple
