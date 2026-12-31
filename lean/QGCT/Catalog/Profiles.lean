module

public import QGCT.Catalog.TailMenus
public import QGCT.Separation.Prices

/-!
# What global optimal width can certify about a fixed language

The family of prices obeying the same high threshold tests and exact
global width still realizes every legal pattern on the small pools.
For one fixed language the range of singleton profiles is the entire
pointwise interval from zero to true shared circuit complexity.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Tail

open Cslib.Complexity Cslib.Encoding

/-- Identical answers on all high tests and on all sufficiently large
requests, plus the exact full-menu budget of actual shared gate count. -/
structure CommonAt (p : Price m) : Prop where
  upper (S : Pool m) (r : ℕ) (hr : 2 * block m ≤ r) :
    p.value S ≤ r ↔ poolCost S ≤ r + 2 * block m
  large (S : Pool m) (hs : 5 * block m ≤ S.ncard) :
    p.value S = poolCost S - 2 * block m
  width (R b : ℕ) (hr : 2^(2^m)-m ≤ R) :
    Fits p R b ↔ menuWidth m R ≤ b

def Common (p : Prices) := ∀ m, 14 ≤ m → CommonAt (p m)

theorem common_extend (hm : 14 ≤ m) (p : Price m) : CommonAt (extend p) where
  upper S _ h := same_upper p S h
  large _ h := large hm p h
  width _ _ h := exact_width hm h p

theorem CommonAt.exceptions {p q : Price m} (hp : CommonAt p) (hq : CommonAt q)
    (hm : 14 ≤ m) :
    Fintype.card {S : Pool m // p.value S ≠ q.value S} ≤ 2 ^ (15 * block m) := by
  have hs : {S : Pool m | p.value S ≠ q.value S} ⊆
      Small (BooleanFunction m) (5 * block m) := by
    intro S hS
    by_contra hn
    have hl : 5 * block m ≤ S.ncard := (not_le.mp hn).le
    exact hS ((hp.large S hl).trans (hq.large S hl).symm)
  exact (Fintype.card_le_of_injective (Set.inclusion hs)
    (Set.inclusion_injective hs)).trans (low_count hm)

/-- The low-dimensional terms are left alone. -/
def family (p : Prices) : Prices := fun n => if 14 ≤ n then extend (p n) else p n

theorem common_family (p : Prices) : Common (family p) := by
  intro n hn
  unfold family
  rw [ite_eq_left hn]
  exact common_extend hn _

theorem preserve (p : Prices) (S : Pool m) (hs : S.ncard ≤ block m) :
    (family p m).value S = (p m).value S := by
  unfold family
  split
  · exact small (by assumption) _ hs
  rfl

theorem preserve_single (p : Prices) (f : BooleanFunction m) :
    (family p m).value {f} = (p m).value {f} := by
  apply preserve
  rw [Set.ncard_singleton]
  exact Nat.pow_pos (by decide)

theorem preserve_language (p : Prices) (L : Language Bool) :
    slicePrice (family p) L = slicePrice p L :=
  funext fun _ => preserve_single _ _

/-- All languages simultaneously receive the true price up to the given cap. -/
def capped (h : ℕ → ℕ) : Prices := family (fun n => clip (optimalPrice n) (h n))

theorem common_capped (h : ℕ → ℕ) : Common (capped h) := common_family _

theorem capped_singleton (h : ℕ → ℕ) (f : BooleanFunction m) :
    (capped h m).value {f} = min (complexity interpretation (single f)) (h m) := by
  unfold capped
  rw [preserve_single]
  exact congrArg (fun x => min x (h m)) (optimalPrice_singleton f)

/-- Even with all the stated common information, the profile of any fixed
language can be chosen arbitrarily subject only to the usual price bound. -/
theorem fixed_language (L : Language Bool) (h : ℕ → ℕ) :
    (∃ p : Prices, Common p ∧ slicePrice p L = h) ↔
      ∀ m, h m ≤ complexity interpretation (single (L.slice m)) := by
  constructor
  · rintro ⟨p,_,rfl⟩ m
    exact (p m).circuit_bound _
  intro hh
  refine ⟨capped h, common_capped h, funext fun m => ?_⟩
  exact (capped_singleton h (L.slice m)).trans (min_eq_right (hh m))

/-- One pair works for every singleton function in every arity. -/
theorem extremes : ∃ p q : Prices, Common p ∧ Common q ∧
    ∀ m (f : BooleanFunction m), (p m).value {f} = complexity interpretation (single f) ∧
      (q m).value {f} = 0 := by
  refine ⟨family optimalPrice, capped (fun _ => 0), common_family _, common_capped _,
    fun m f => ⟨(preserve_single _ _).trans (optimalPrice_singleton f), ?_⟩⟩
  rw [capped_singleton,min_zero]

theorem PPoly_iff_common (L : Language Bool) :
    L ∈ PPolyOn encBits ↔ ∀ p : Prices, Common p → PolynomiallyBounded (slicePrice p L) := by
  refine ⟨fun h p _ => price_polynomial_of_PPoly h p,fun h => (PPoly_iff_all_prices L).mpr ?_⟩
  intro p
  rw [← preserve_language]
  exact h _ (common_family p)

end Tail

end QGCT.Catalog
