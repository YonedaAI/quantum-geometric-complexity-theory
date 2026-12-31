module

public import QGCT.Catalog.ReducedScale
public import QGCT.Catalog.Growth

/-!
# Near-optimal executable catalogs for all thresholds at once

Every exact threshold menu has to cover the last feasible layer. Filtering
gate labelings in the syntactic catalog achieves its binary width within a
linear additive term for all budgets up to 4^m. This comparison allows
completely arbitrary sets of functions at the entries of a competitor.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- A family of subsets for each strict threshold below a fixed cutoff. -/
def Thresholds {b : ℕ} (m R : ℕ) (T : Fin R → Fin (2^b) → Pool m) :=
  ∀ a S, min (poolCost S) R ≤ a.val ↔ ∃ i, S ⊆ T a i

/-- The optimal common binary width of unrestricted threshold menus. -/
def menuWidth (m R : ℕ) := Finset.univ.sup (fun a : Fin R => width m a.val)

theorem width_le_menu (m : ℕ) {R : ℕ} (a : Fin R) : width m a.val ≤ menuWidth m R := by
  unfold menuWidth
  exact Finset.le_sup (f := fun i : Fin R => width m i.val) (Finset.mem_univ a)

theorem Thresholds.exact {R b : ℕ} {T : Fin R → Fin (2^b) → Pool m}
    (h : Thresholds m R T) (a : Fin R) : Exact m a.val (T a) := by
  intro S
  rw [← h a S]
  omega

theorem Thresholds.lower {R b : ℕ} {T : Fin R → Fin (2^b) → Pool m}
    (h : Thresholds m R T) : menuWidth m R ≤ b :=
  Finset.sup_le (fun a _ => (h.exact a).width_le)

theorem exact_pad {b : ℕ} (h : width m r ≤ b) :
    ∃ T : Fin (2^b) → Pool m, Exact m r T := by
  let index (i : Fin (2^b)) : Fin (2^width m r) :=
    if hi : i.val < 2^width m r then ⟨i.val,hi⟩ else ⟨0,Nat.pow_pos (by decide)⟩
  refine ⟨compact m r ∘ index, ?_⟩
  intro S
  rw [compact_exact m r S]
  constructor
  · rintro ⟨j,hj⟩
    let i := j.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    have he : index i = j := by
      unfold index
      split
      · rfl
      rename_i hn
      exact False.elim (hn j.isLt)
    exact ⟨i,by simpa only [Function.comp_apply,he] using hj⟩
  rintro ⟨i,hi⟩
  exact ⟨index i,hi⟩

theorem thresholds_iff (m R b : ℕ) :
    (∃ T : Fin R → Fin (2^b) → Pool m, Thresholds m R T) ↔ menuWidth m R ≤ b := by
  constructor
  · rintro ⟨T,hT⟩
    exact hT.lower
  intro h
  have ha : ∀ a : Fin R, width m a.val ≤ b :=
    fun a => (width_le_menu m a).trans h
  choose T hT using fun a => exact_pad (ha a)
  refine ⟨T, fun a S => ?_⟩
  rw [← hT a S]
  omega

namespace Reduced

/-- The last included threshold uses exactly `r` gates. -/
def menu (m r : ℕ) (a : Fin (r+1)) := uniform m r a.val

theorem menu_exact (m r : ℕ) : Thresholds m (r+1) (menu m r) := by
  intro a S
  rw [menu, ← uniform_iff (Nat.le_of_lt_succ a.isLt) S]
  omega

theorem near_optimal (h : r ≤ 4^m) : bits m r ≤ width m r + 24*r + 3 := by
  rcases le_total r m with hr|hr
  · have := small_budget hr
    have := width_lower m r
    omega
  have := large_budget hr
  have := width_large_lower hr h
  omega

theorem menu_bounds (h : r ≤ 4^m) :
    width m r ≤ menuWidth m (r+1) ∧ menuWidth m (r+1) ≤ bits m r ∧
    bits m r ≤ width m r + 24*r + 3 := by
  refine ⟨?_, (menu_exact m r).lower, near_optimal h⟩
  simpa only [Fin.val_last] using width_le_menu m (Fin.last r)

theorem competitor {b : ℕ} {T : Fin (r+1) → Fin (2^b) → Pool m}
    (h : r ≤ 4^m) (ht : Thresholds m (r+1) T) :
    bits m r ≤ b + 24*r + 3 := by
  obtain ⟨ha,_,hc⟩ := menu_bounds h
  have := ht.lower
  omega

/-- The same menu for a cutoff given directly, with no successor cast. -/
def capped (m R : ℕ) (a : Fin R) := uniform m (R-1) a.val

theorem capped_exact (m R : ℕ) : Thresholds m R (capped m R) := by
  intro a S
  rw [capped, ← uniform_iff (show a.val ≤ R-1 by omega) S]
  omega

theorem capped_competitor {b R : ℕ} {T : Fin R → Fin (2^b) → Pool m}
    (h : R-1 ≤ 4^m) (ht : Thresholds m R T) : bits m (R-1) ≤ b + 24*(R-1) + 3 := by
  cases R with
  | zero =>
    exact ((bits_reduced m 0).trans (bits_poly m 0)).trans (by simp)
  | succ r =>
    simpa only [Nat.add_sub_cancel] using competitor h ht

end Reduced

end QGCT.Catalog
