module

public import QGCT.Catalog.PairLoss

/-!
# How many pools must change to erase all singleton costs?

Require adjoining the ordinary inputs to leave a price unchanged. The
minimum number of disagreements between prices exact and zero on all
singletons is then N^(2+o(1)), where N is the number of functions.
The lower bound already counts only pairs. The upper construction
also has the exact full-menu width of ordinary complexity.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

open Tail

variable {p q : Price m}

/-- A stronger condition than giving the input pool price zero. -/
def Neutral (p : Price m) := ∀ S, p.value (S ∪ inputs m) = p.value S

theorem neutral_optimal (m : ℕ) : Neutral (optimalPrice m) := by
  intro S
  refine le_antisymm ?_ ((optimalPrice m).mono Set.subset_union_left)
  obtain ⟨c,hc⟩ := poolCost_spec S
  exact poolCost_le c (Set.union_subset hc (inputs_subset_available _))

theorem cost_inputs (S : Pool m) : poolCost (S ∪ inputs m) = poolCost S :=
  neutral_optimal m S

theorem Neutral.hybrid_price (h : Neutral p) : Neutral (hybrid p) := by
  intro S
  rw [value,value,cost_inputs,h]

theorem Neutral.augmented (h : Neutral q) (hz : ∀ f, q.value {f} = 0) : FreeSingles q := by
  intro f
  rw [← Set.singleton_union,h,hz]

/-- A comparison with genuine input neutrality on both sides. -/
structure Endpoints (p q : Price m) : Prop where
  left : Neutral p
  right : Neutral q
  exactCost : ExactSingles p
  zeroCost : ∀ f, q.value {f} = 0

def maximal (m : ℕ) := hybrid (optimalPrice m)
def minimal (m : ℕ) := hybrid (clip (optimalPrice m) 0)

theorem endpoints (m : ℕ) : Endpoints (maximal m) (minimal m) where
  left := (neutral_optimal m).hybrid_price
  right := Neutral.hybrid_price (by intro S; simp [clip])
  exactCost f := (keep_singleton _ _).trans (optimalPrice_singleton f)
  zeroCost f := (keep_singleton _ _).trans (min_zero _)

theorem attainable (m : ℕ) :
    ∃ d, ∃ p q : Price m, Endpoints p q ∧ Fintype.card (differing p q) = d :=
  ⟨_,_,_,endpoints m,rfl⟩

def minimum (m : ℕ) := Nat.find (attainable m)

theorem minimum_spec (m : ℕ) :
    ∃ p q : Price m, Endpoints p q ∧ Fintype.card (differing p q) = minimum m :=
  Nat.find_spec (attainable m)

theorem minimum_le (h : Endpoints p q) : minimum m ≤ Fintype.card (differing p q) :=
  Nat.find_min' (attainable m) ⟨p,q,h,rfl⟩

theorem minimum_upper (m : ℕ) : minimum m ≤ Fintype.card (exceptional m) :=
  (minimum_le (endpoints m)).trans (differing_le _ _)

/-- A two-sided integral formulation of the limiting exponent two. -/
theorem exponent_two (t : ℕ) (ht : 0 < t) :
    ∃ M : ℕ, ∀ m ≥ M, (2^(2^m))^(2*t-1) ≤ minimum m ^ t ∧
      minimum m ^ t ≤ (2^(2^m))^(2*t+1) := by
  obtain ⟨U,hU⟩ := many_pairs t ht
  obtain ⟨V,hV⟩ := thin t ht
  refine ⟨max U V,fun m hm => ⟨?_,
    (Nat.pow_le_pow_left (minimum_upper m) _).trans (hV m (by omega))⟩⟩
  obtain ⟨p,q,h,hc⟩ := minimum_spec m
  rw [← hc]
  exact (hU m (by omega) p q h.exactCost (h.right.augmented h.zeroCost)).trans
    (Nat.pow_le_pow_left (pairs_le p q) _)

/-- The same upper construction has the exact width of true complexity
for every full cap. The exceptional family is independent of the budget. -/
theorem sharp_pair (hm : 14 ≤ m) :
    ∃ p q : Price m, Endpoints p q ∧ differing p q ⊆ exceptional m ∧
      ∀ R b, 2^(2^m)-m ≤ R →
        (Fits p R b ↔ menuWidth m R ≤ b) ∧ (Fits q R b ↔ menuWidth m R ≤ b) := by
  refine ⟨_,_,endpoints m,?_,fun _ _ h => ⟨full_width hm h _,full_width hm h _⟩⟩
  intro S hs
  by_contra hn
  exact hs ((common _ hn).trans (common _ hn).symm)

end Sparse

end QGCT.Catalog
