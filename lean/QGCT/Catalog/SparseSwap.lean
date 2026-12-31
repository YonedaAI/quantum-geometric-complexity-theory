module

public import QGCT.Catalog.Neutral
public import QGCT.Catalog.OnePair

/-!
# A sparse input-swap ambiguity on every fixed language

The exceptional family is fixed before choosing a language or any
initial testing budget. Both prices remain unchanged by adjoining
the ordinary inputs. On every pool outside the exceptional family
they equal the same shifted shared gate cost.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

open Tail Cslib.Complexity Cslib.Encoding
open Auxiliary (Neighbor paid paid_value paid_self paid_lower paid_move one_adjacent swaps
  swaps_le overhead include_inputs)

variable {p q : Price m}

theorem neutral_paid (g : BooleanFunction m) (k : ℕ) : Neutral (paid g k) := by
  intro S
  rw [paid_value,paid_value,cost_inputs,include_inputs]

/-- The entire low, high and width specification on one side. -/
structure Tests (k : ℕ) (p : Price m) : Prop where
  neutral : Neutral p
  initial (r : ℕ) (hr : r < min k (budget m)) (S : Pool m) :
    p.value S ≤ r ↔ poolCost S ≤ r
  outside (S : Pool m) (hs : S ∉ exceptional m) :
    p.value S = poolCost S - budget m
  upper (r : ℕ) (hr : budget m ≤ r) (S : Pool m) :
    p.value S ≤ r ↔ poolCost S ≤ r + budget m
  width (hm : 14 ≤ m) (R b : ℕ) (hr : 2^(2^m)-m ≤ R) :
    Fits p R b ↔ menuWidth m R ≤ b

theorem test_paid (g : BooleanFunction m) (k : ℕ) : Tests k (hybrid (paid g k)) where
  neutral := (neutral_paid g k).hybrid_price
  initial r hr S := by rw [value,paid_value]; omega
  outside _ hs := common _ hs
  upper _ hr S := upper _ S hr
  width hm _ _ hr := full_width hm hr _

theorem Tests.differences (hp : Tests k p) (hq : Tests k q) :
    differing p q ⊆ exceptional m := by
  intro S hs
  by_contra hn
  exact hs ((hp.outside S hn).trans (hq.outside S hn).symm)

theorem swap_pair (f : BooleanFunction m) (k : ℕ) :
    ∃ p q : Price m, Tests k p ∧ Tests k q ∧ Neighbor p q ∧
      p.value {f} = min (complexity interpretation (single f)) k ∧
      complexity interpretation (single f) ≤ swaps m * q.value {f} + overhead m := by
  obtain ⟨σ,hσ,hd⟩ := one_adjacent f
  refine ⟨_,_,test_paid f k,test_paid (Auxiliary.rename σ f) k,⟨σ,hσ,?_⟩,?_,?_⟩
  · intro S
    rw [value,value,Auxiliary.cost_move,paid_move]
  · rw [keep_singleton,paid_self]
  rw [keep_singleton]
  exact hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (paid_lower _ _ _)) _)

/-- The comparison uses the same physical target in every arity. -/
theorem language_swap (L : Language Bool) (k : ℕ → ℕ) :
    ∃ p q : Prices, (∀ m, Tests (k m) (p m) ∧ Tests (k m) (q m) ∧ Neighbor (p m) (q m)) ∧
      (∀ m, slicePrice p L m = min (complexity interpretation (single (L.slice m))) (k m)) ∧
      (∀ m, complexity interpretation (single (L.slice m)) ≤
        swaps m * slicePrice q L m + overhead m) ∧
      (PolynomiallyBounded (slicePrice q L) ↔ L ∈ PPolyOn encBits) := by
  choose p q hm using fun m => swap_pair (L.slice m) (k m)
  refine ⟨p,q,fun m => ⟨(hm m).1,(hm m).2.1,(hm m).2.2.1⟩,fun m => (hm m).2.2.2.1,
    fun m => (hm m).2.2.2.2,⟨fun hq => ?_,fun h => price_polynomial_of_PPoly h q⟩⟩
  have hu : PolynomiallyBounded (fun m => m*m * slicePrice q L m + overhead m) := by
    unfold overhead
    fun_prop
  rw [mem_PPolyOn_encBits_iff,mem_PPoly]
  exact hu.mono_of_le (fun m => (hm m).2.2.2.2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (swaps_le m)) _))

theorem PPoly_iff_swap (L : Language Bool) {k : ℕ → ℕ} (hk : PolynomiallyBounded k) :
    L ∈ PPolyOn encBits ↔
      ∀ p q : Prices, (∀ m, Tests (k m) (p m) ∧ Tests (k m) (q m) ∧ Neighbor (p m) (q m)) →
        (PolynomiallyBounded (slicePrice p L) ↔ PolynomiallyBounded (slicePrice q L)) := by
  constructor
  · exact fun h p q _ => iff_of_true (price_polynomial_of_PPoly h p) (price_polynomial_of_PPoly h q)
  intro h
  obtain ⟨p,q,hm,hp,_,he⟩ := language_swap L k
  apply he.mp
  apply (h p q hm).mp
  exact hk.mono_of_le (fun m => (hp m).le.trans (min_le_right _ _))

end Sparse

end QGCT.Catalog
