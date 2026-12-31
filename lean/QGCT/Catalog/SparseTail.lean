module

public import QGCT.Catalog.ShannonWindow
public import QGCT.Catalog.TailMenus

/-!
# A common high price with a near-quadratic exceptional family

The population N here is the number of Boolean functions. Keeping
all singleton profiles intact requires only a common exceptional
family of at most N^(2+o(1)) pools, among the 2^N possible pools.
The high threshold labels are shifted by one singleton budget.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

open Tail

/-- Keep a prescribed low price up to the worst singleton cost,
with one common shifted price after twice that cost. -/
def hybrid (p : Price m) : Price m where
  value S := max (poolCost S - budget m) (min (p.value S) (budget m))
  mono _ _ h := max_le_max
    (Nat.sub_le_sub_right ((optimalPrice m).mono h) _) (min_le_min (p.mono h) le_rfl)
  free := by
    rw [show poolCost (inputs m) = 0 from (optimalPrice m).free,p.free]
    simp
  step S o v hv := by
    have h : poolCost (insert (applyGate o v) S) ≤ poolCost S + 1 :=
      (optimalPrice m).step S o v hv
    have := p.step S o v hv
    omega

theorem value (p : Price m) (S : Pool m) :
    (hybrid p).value S = max (poolCost S - budget m) (min (p.value S) (budget m)) :=
  rfl

theorem keep (p : Price m) {S : Pool m} (h : poolCost S ≤ budget m) :
    (hybrid p).value S = p.value S := by
  have hp : p.value S ≤ poolCost S := greatest_price S p
  rw [value]
  omega

theorem keep_singleton (p : Price m) (f : BooleanFunction m) :
    (hybrid p).value {f} = p.value {f} :=
  keep p ((optimalPrice_singleton _).le.trans (charge f))

theorem tail (p : Price m) {S : Pool m} (hs : 2*budget m ≤ poolCost S) :
    (hybrid p).value S = poolCost S - budget m := by
  rw [value]
  omega

theorem upper (p : Price m) (S : Pool m) (hr : budget m ≤ r) :
    (hybrid p).value S ≤ r ↔ poolCost S ≤ r + budget m := by
  rw [value]
  omega

theorem upper_layer (p : Price m) {b : ℕ} (hr : budget m ≤ r) :
    AtMost (hybrid p) r b ↔ AtMost (optimalPrice m) (r + budget m) b :=
  at_most_congr (fun S => upper p S hr)

theorem affordable (hm : 14 ≤ m) : budget m ≤ 2 * block m := by
  unfold budget
  apply max_le
  · have := margin hm
    have := Nat.lt_two_pow_self (n := m)
    omega
  apply Finset.sup_le
  intro f _
  rw [← optimalPrice_singleton]
  change poolCost {f} ≤ 2 * block m
  have h := pool_upper hm {f}
  rw [Set.ncard_singleton] at h
  have := margin hm
  have := Nat.lt_two_pow_self (n := m)
  omega

theorem low_layer (hm : 14 ≤ m) (p : Price m) {b : ℕ} (hb : 15 * block m ≤ b)
    (hr : r < budget m) : AtMost (hybrid p) r b := by
  apply low_fits hm _ hb
  intro S hS
  rw [value] at hS
  have := margin hm
  have := Nat.lt_two_pow_self (n := m)
  have := pool_card_le S
  have := affordable hm
  omega

theorem full_width (hm : 14 ≤ m) {R b : ℕ} (hr : 2^(2^m)-m ≤ R) (p : Price m) :
    Fits (hybrid p) R b ↔ menuWidth m R ≤ b := by
  have hw := below_width hm hr
  have hb := affordable hm
  constructor
  · intro h
    have hu : menuWidth m R ≤ max b (15 * block m) := by
      apply (optimal_fits _ _ _).mp
      intro a
      by_cases ha : a.val < 2 * budget m
      · exact low_optimal hm (le_max_right _ _) (by omega)
      have he := h ⟨a.val - budget m,by omega⟩
      have ht := (upper_layer p (r := a.val - budget m) (by omega)).mp he
      rw [Nat.sub_add_cancel (by omega)] at ht
      exact ht.widen (le_max_left _ _)
    omega
  intro h a
  by_cases ha : a.val < budget m
  · exact low_layer hm p (by omega) ha
  apply (upper_layer p (by omega)).mpr
  by_cases hk : a.val + budget m < R
  · exact (optimal_fits _ _ _).mpr h ⟨_,hk⟩
  exact at_top _ _ (by omega)

/-- A single exceptional family works simultaneously for *all* source prices. -/
def exceptional (m : ℕ) := requests m (2*budget m)

theorem common (p : Price m) {S : Pool m} (hs : S ∉ exceptional m) :
    (hybrid p).value S = poolCost S - budget m :=
  tail p (not_le.mp hs).le

theorem thin (t : ℕ) (ht : 0 < t) :
    ∃ M : ℕ, ∀ m ≥ M, Fintype.card (exceptional m) ^ t ≤ (2^(2^m)) ^ (2*t+1) :=
  eventual_count t ht

def differing (p q : Price m) := {S : Pool m | p.value S ≠ q.value S}

theorem differing_le (p q : Price m) :
    Fintype.card (differing (hybrid p) (hybrid q)) ≤ Fintype.card (exceptional m) := by
  have he : differing (hybrid p) (hybrid q) ⊆ exceptional m := by
    intro S hS
    by_contra hn
    exact hS ((common p hn).trans (common q hn).symm)
  exact Fintype.card_le_of_injective (Set.inclusion he) (Set.inclusion_injective he)

end Sparse

end QGCT.Catalog
