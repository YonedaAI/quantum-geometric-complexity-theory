module

public import QGCT.Catalog.Adjacent
public import QGCT.Catalog.Orientation

/-!
# Giving the additional wire a fixed price

Charge a chosen number of gates to make the extra wire available.
A pool can always be computed directly. Thus the initial threshold
ideals are exactly those of ordinary shared complexity, with every
answer preserved up to the chosen cutoff.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

open Tail

/-- Direct computation or computation with a paid additional wire. -/
def paid (g : BooleanFunction m) (k : ℕ) : Price m where
  value S := min (poolCost S) (k + (price g).value S)
  mono _ _ h := min_le_min ((optimalPrice _).mono h) (Nat.add_le_add_left ((price g).mono h) _)
  free := by rw [show poolCost (inputs m) = 0 from (optimalPrice m).free,zero_min]
  step S o v hv := by
    have h : poolCost (insert (applyGate o v) S) ≤ poolCost S + 1 :=
      (optimalPrice m).step S o v hv
    have := (price g).step S o v hv
    omega

theorem paid_value (g : BooleanFunction m) (k : ℕ) (S : Pool m) :
    (paid g k).value S = min (poolCost S) (k + (price g).value S) := rfl

theorem paid_lower (g : BooleanFunction m) (k : ℕ) (S : Pool m) :
    (price g).value S ≤ (paid g k).value S := by
  rw [paid_value]
  exact le_min (greatest_price _ _) (Nat.le_add_left _ _)

theorem paid_self (f : BooleanFunction m) (k : ℕ) :
    (paid f k).value {f} = min (complexity interpretation (single f)) k := by
  rw [paid_value,price_zero,Nat.add_zero]
  exact congrArg (fun y => min y k) (optimalPrice_singleton f)

theorem paid_move (σ : Equiv.Perm (Fin m)) (g : BooleanFunction m) (k : ℕ) (S : Pool m) :
    (paid (rename σ g) k).value (move σ S) = (paid g k).value S := by
  rw [paid_value,paid_value,cost_move,price_move]

/-- All initial thresholds common to a pair of diagrams are genuine
gate ideals with the original threshold labels. -/
def Initial (p : Price m) (k : ℕ) :=
  ∀ r, r < k → r < 2 * block m → ∀ S, p.value S ≤ r ↔ poolCost S ≤ r

theorem paid_initial (g : BooleanFunction m) (k : ℕ) : Initial (paid g k) k := by
  intro r hr _ S
  rw [paid_value]
  omega

theorem Initial.tail {p : Price m} (h : Initial p k) : Initial (extend p) k := by
  intro r hr hb S
  rw [pointwise]
  have := h r hr hb S
  omega

theorem Initial.equal {p : Price m} (h : Initial p k) (S : Pool m)
    (hk : poolCost S ≤ k) (hb : poolCost S ≤ 2 * block m) :
    p.value S = poolCost S := by
  have hu : p.value S ≤ poolCost S := greatest_price S p
  by_contra hn
  have := (h (p.value S) (by omega) (by omega) S).mp le_rfl
  omega

theorem Initial.low_width {p : Price m} (h : Initial p k) {R b : ℕ}
    (hk : R ≤ k) (hb : R ≤ 2 * block m) :
    Fits p R b ↔ menuWidth m R ≤ b := by
  rw [← optimal_fits]
  unfold Fits
  exact forall_congr' (fun a => at_most_congr (h a.val (by omega) (by omega)))

/-- Leave the small arities unmodified as in the full profile theorem. -/
def normalize (p : Price m) := if 14 ≤ m then extend p else p

theorem normalize_small (p : Price m) (f : BooleanFunction m) :
    (normalize p).value {f} = p.value {f} := by
  unfold normalize
  split
  · exact singleton (by assumption) _ _
  rfl

theorem normalize_high (hm : 14 ≤ m) (p : Price m) : CommonAt (normalize p) := by
  rw [normalize,ite_eq_left hm]
  exact common_extend hm _

theorem Initial.normalize_price {p : Price m} (h : Initial p k) : Initial (normalize p) k := by
  unfold normalize
  split
  · exact h.tail
  exact h

theorem normalize_move (σ : Equiv.Perm (Fin m)) (g : BooleanFunction m) (k : ℕ)
    (S : Pool m) :
    (normalize (paid (rename σ g) k)).value (move σ S) =
      (normalize (paid g k)).value S := by
  unfold normalize
  split
  · rw [pointwise,pointwise,cost_move,paid_move]
  exact paid_move _ _ _ _

end Auxiliary

end QGCT.Catalog
