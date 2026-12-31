module

public import QGCT.Gap.TupleDecoder

/-!
# Two additional gates per label in the limit

For each tolerance, fix the low block once. Enlarging the
high address now amortizes the entire low minterm library.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {r c t : ℕ} {v : Table n d} {f : BooleanFunction m}

theorem fast (hc : 0 < c) :
    ∃ d₀, ∀ d ≥ d₀, ∃ t, Budget d t ∧ c*t ≤ (2*c+1)*2^d := by
  let k := 4*c
  have hk : 0 < k := by unfold k; omega
  obtain ⟨r₀,hr⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_pow_le_pow (c*(k*2^k+1)) 1 (show 1 < 2 by decide))
  refine ⟨k+r₀+1,fun d hd => ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ d by omega)
  refine ⟨_,blocks hk r,?_⟩
  have h₁ : 2*c+1 ≤ 2^k := by
    have := Nat.lt_two_pow_self (n:=k)
    unfold k at *
    omega
  have h₂ : c*(k*2^k+r) ≤ 2^r := by
    have h := hr r (by omega)
    rw [pow_one] at h
    have he : k*2^k ≤ k*2^k*r := Nat.le_mul_of_pos_right _ (by omega)
    apply le_trans _ h
    rw [mul_assoc c (k*2^k+1) r]
    apply Nat.mul_le_mul_left
    rw [add_mul,one_mul]
    omega
  apply (Nat.mul_le_mul_left c (priceTag_bound hk r)).trans
  rw [pow_add]
  linarith only [h₂,Nat.mul_le_mul_right (2^r) h₁]

theorem Presents.charge (hv : Presents v f) (h : Budget d t) :
    maximumPrice {f} ≤ maximumPrice (Set.range v) + t ∧
    (∀ N, batchCost {f} N ≤ batchCost (Set.range v) N + N*t) ∧
    gates f ≤ poolCost (Set.range v) + t := by
  obtain ⟨_,a,b,rfl⟩ := hv
  exact ⟨readout_price h a b v,readout_batch h a b v,readout_cost h a b v⟩

theorem Presents.uniform (hv : Presents v f) :
    maximumPrice {f} ≤ maximumPrice (Set.range v) + 3*2^d ∧
    (∀ N, batchCost {f} N ≤ batchCost (Set.range v) N + N*(3*2^d)) ∧
    gates f ≤ poolCost (Set.range v) + 3*2^d := by
  simpa using hv.charge (Tuple.uniform d)

end QGCT.Gap.Tuple
