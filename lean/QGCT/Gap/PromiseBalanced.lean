module

public import QGCT.Gap.PromiseExact

/-!
# Balanced tests and the price gap of the chosen completion

The same masked completion witnesses a low price,
unconditional balance and all sparse-table lower bounds.
At a sharp inversion threshold one mask consumes no
part of the savings.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics
variable {S : Finset (BitString n)} {x : BitString n} {F : Wire (n+7*m+r)}
  {p : Program signature (n+7*m+r) k} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single
variable {H : Wire (n+7*(m+1)+1)} {d b t : ℕ}

theorem savings_mask (hf : ¬Static f)
    (hh : ∀ x ∈ sparseSet f m r, F x = hard f m r x) :
    maximumPrice {hard f m r} + (poolCost {f}:ℝ) + (m:ℝ)/2 ≤
      (poolCost {F}:ℝ) + maximumPrice {f} + r := by
  have hc : (poolCost {f}:ℝ) + 11*m + 3*r ≤ poolCost {F} := by
    exact_mod_cast sparse_pool hf hh
  have hp : maximumPrice {hard f m r} ≤ maximumPrice {chain f m} + 4*r :=
    price_upper (chain f m) r
  linarith only [hc,hp,chain_price f m]

theorem finite_mask (hf : ¬Static f)
    (hh : ∀ x ∈ sparseSet f m r, F x = hard f m r x) (N : ℕ) :
    batchCost {hard f m r} N + N*poolCost {f} + m*(N/2) ≤
      N*poolCost {F} + batchCost {f} N + N*r := by
  have hc := Nat.mul_le_mul_left N (sparse_pool hf hh)
  have hp : batchCost {hard f m r} N ≤ batchCost {chain f m} N + N*(4*r) :=
    batch_upper (chain f m) r N
  have hu := chain_batch f m N
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc N 3,mul_comm N 3,Nat.mul_assoc] at hc
  rw [← Nat.mul_assoc N 4,mul_comm N 4,Nat.mul_assoc] at hp
  omega

theorem Sharp.price (h : Sharp f) (hh : ∀ x ∈ sparseSet f (m+1) 1,
    H x = hard f (m+1) 1 x) :
    maximumPrice {hard f (m+1) 1} + (poolCost {f}:ℝ) + ((m:ℝ)+1)/2 ≤
      (poolCost {H}:ℝ) + maximumPrice {f} := by
  have hc : (poolCost {f}:ℝ) + 11*(m+1) + 4 ≤ poolCost {H} := by
    exact_mod_cast h.minimum hh
  have hp : maximumPrice {hard f (m+1) 1} ≤ maximumPrice {chain f (m+1)} + 4*1 :=
    by simpa [hard] using price_upper (chain f (m+1)) 1
  have hu := chain_price f (m+1)
  push_cast at hu
  linarith only [hc,hp,hu]

theorem Sharp.batch (h : Sharp f) (hh : ∀ x ∈ sparseSet f (m+1) 1,
    H x = hard f (m+1) 1 x) (N : ℕ) :
    batchCost {hard f (m+1) 1} N + N*poolCost {f} + (m+1)*(N/2) ≤
      N*poolCost {H} + batchCost {f} N := by
  have hc := Nat.mul_le_mul_left N (h.minimum hh)
  have hp : batchCost {hard f (m+1) 1} N ≤ batchCost {chain f (m+1)} N + N*(4*1) :=
    batch_upper (chain f (m+1)) 1 N
  have hu := chain_batch f (m+1) N
  rw [Nat.mul_add,Nat.mul_add] at hc
  omega

theorem balanced (hf : ¬Static f) (m r : ℕ) :
    ∃ h : Wire (n+7*m+(r+1)), ∃ S : Finset (BitString (n+7*m+(r+1))),
      IsBalancedTable h ∧
      (∀ I, I.card ≤ r → SameSlices I h (easy n m (r+1))) ∧
      64^m * S.card ≤ (4*m+1)*13^m * 2^(n+7*m+(r+1)) ∧
      ∀ F, (∀ x ∈ S, F x = h x) →
        poolCost {f} + 11*m + 3*(r+1) ≤ poolCost {F} ∧
        binarySize h ≤ binarySize F ∧ minimumNot h ≤ minimumNot F ∧
        maximumPrice {h} + (poolCost {f}:ℝ) + (m:ℝ)/2 ≤
          (poolCost {F}:ℝ) + maximumPrice {f} + (r+1) ∧
        ∀ N, batchCost {h} N + N*poolCost {f} + m*(N/2) ≤
          N*poolCost {F} + batchCost {f} N + N*(r+1) := by
  refine ⟨hard f m (r+1),sparseSet f m (r+1),maskParity_balanced _ _,
    fun _ h => maskParity_sameSlices _ _ (Nat.lt_succ_of_le h),
    sparseSet_fraction _ _ _,fun _ hh => ?_⟩
  have hp := savings_mask hf hh
  rw [Nat.cast_succ] at hp
  exact ⟨sparse_pool hf hh,sparse_binary hf hh,sparse_minimum hh,hp,finite_mask hf hh⟩

theorem Sharp.balanced (h : Sharp f) (m : ℕ) :
    ∃ z : Wire (n+7*(m+1)+1), ∃ S : Finset (BitString (n+7*(m+1)+1)),
      IsBalancedTable z ∧ poolCost {z} = poolCost {f} + 11*(m+1) + 4 ∧
      64^(m+1) * S.card ≤ (4*(m+1)+1)*13^(m+1) * 2^(n+7*(m+1)+1) ∧
      ∀ H, (∀ x ∈ S, H x = z x) →
        (∀ k b t, GateCounts H k b t → GateCounts z k b t) ∧
        maximumPrice {z} + (poolCost {f}:ℝ) + ((m:ℝ)+1)/2 ≤
          (poolCost {H}:ℝ) + maximumPrice {f} ∧
        ∀ N, batchCost {z} N + N*poolCost {f} + (m+1)*(N/2) ≤
          N*poolCost {H} + batchCost {f} N :=
  ⟨hard f (m+1) 1,sparseSet f (m+1) 1,maskParity_balanced _ 0,h.cost m,
    sparseSet_fraction _ _ _,fun _ hh => ⟨fun _ _ _ => h.dominates hh,h.price hh,h.batch hh⟩⟩

end QGCT.Gap.PairTests.Isolation.Promise
