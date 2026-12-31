module

public import QGCT.Catalog.Ternary

/-!
# Preserving every legal price on small pools inside one common high profile

Let B be one sixteenth of the number of Boolean functions. Cap any price
at 2B and take the larger of this value and the true gate count minus
2B. Every legal price is preserved on pools of size at most B. All the
resulting prices agree on the remaining high layers.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Tail

/-- Clipping a legal price retains the gate bound. -/
def clip (p : Price m) (c : ℕ) : Price m where
  value S := min (p.value S) c
  mono := fun _ _ h => min_le_min (p.mono h) le_rfl
  free := by rw [p.free,zero_min]
  step := by
    intro S o v hv
    have := p.step S o v hv
    omega

/-- The common high profile, with an arbitrary prescribed low price. -/
def extend (p : Price m) : Price m where
  value S := max (poolCost S - 2 * block m) (min (p.value S) (2 * block m))
  mono := fun _ _ h => max_le_max
    (Nat.sub_le_sub_right ((optimalPrice m).mono h) _) (min_le_min (p.mono h) le_rfl)
  free := by
    rw [show poolCost (inputs m) = 0 from (optimalPrice m).free,p.free]
    simp
  step := by
    intro S o v hv
    have h : poolCost (insert (applyGate o v) S) ≤ poolCost S + 1 :=
      (optimalPrice m).step S o v hv
    have := p.step S o v hv
    omega

theorem pointwise (p : Price m) (S : Pool m) :
    (extend p).value S = max (poolCost S - 2 * block m) (min (p.value S) (2 * block m)) :=
  rfl

theorem low (p : Price m) {S : Pool m} (h : poolCost S ≤ 2 * block m) :
    (extend p).value S = p.value S := by
  have hp : p.value S ≤ poolCost S := greatest_price S p
  rw [pointwise]
  omega

theorem high (p : Price m) {S : Pool m} (h : 4 * block m ≤ poolCost S) :
    (extend p).value S = poolCost S - 2 * block m := by
  rw [pointwise]
  omega

theorem same_upper (p : Price m) (S : Pool m) (hr : 2 * block m ≤ r) :
    (extend p).value S ≤ r ↔ poolCost S ≤ r + 2 * block m := by
  rw [pointwise]
  omega

theorem half_bound {m : ℕ} (hm : 14 ≤ m+1) :
    2 * 2^(2^m) + 2*(m+1) ≤ block (m+1) := by
  have ht := margin hm
  have hu : 4 * 2^(2^m) ≤ block (m+1) := by
    have := Nat.lt_two_pow_self (n := m)
    unfold block
    rw [show 4 = 2^2 by decide,← Nat.pow_add,Nat.pow_succ 2 m]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.lt_two_pow_self (n := m+1)
  omega

/-- The full interval above the two-half base supplies any further
requested functions at cost one apiece. -/
theorem pool_upper (hm : 14 ≤ m) (S : Pool m) :
    poolCost S ≤ block m + S.ncard := by
  cases m with
  | zero => omega
  | succ m =>
    have hx : poolCost S ≤ poolCost (Halves.base m ∪ S) :=
      (optimalPrice _).mono Set.subset_union_right
    have hy := (Halves.full m).cost (Set.subset_union_left (s := Halves.base m) (t := S))
    have hz := Set.ncard_union_le (Halves.base m) S
    have := (Halves.base_size m).trans (half_bound hm)
    omega

theorem small (hm : 14 ≤ m) (p : Price m) {S : Pool m} (hs : S.ncard ≤ block m) :
    (extend p).value S = p.value S :=
  low p (by have := pool_upper hm S; omega)

theorem large (hm : 14 ≤ m) (p : Price m) {S : Pool m} (hs : 5 * block m ≤ S.ncard) :
    (extend p).value S = poolCost S - 2 * block m := by
  apply high
  have := pool_card_le S
  have := margin hm
  have := Nat.lt_two_pow_self (n := m)
  omega

theorem singleton (hm : 14 ≤ m) (p : Price m) (f : BooleanFunction m) :
    (extend p).value {f} = p.value {f} :=
  small hm p (by rw [Set.ncard_singleton]; exact Nat.pow_pos (by decide))

/-- The prices differ on at most an exponentially small fraction of
all pools. This bound is uniform over both choices of the low price. -/
theorem exceptional (hm : 14 ≤ m) (p q : Price m) :
    Fintype.card {S : Pool m // (extend p).value S ≠ (extend q).value S} ≤
      2 ^ (15 * block m) := by
  have hs : {S : Pool m | (extend p).value S ≠ (extend q).value S} ⊆
      Small (BooleanFunction m) (5 * block m) := by
    intro S hS
    by_contra hn
    have hl : 5 * block m ≤ S.ncard := (not_le.mp hn).le
    exact hS ((large hm p hl).trans (large hm q hl).symm)
  exact (Fintype.card_le_of_injective (Set.inclusion hs)
    (Set.inclusion_injective hs)).trans (low_count hm)

end Tail

end QGCT.Catalog
