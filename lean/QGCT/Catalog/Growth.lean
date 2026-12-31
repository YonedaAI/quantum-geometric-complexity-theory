module

public import QGCT.Catalog.Budget

/-!
# Sharp leading order for all larger gate budgets up to 4^m

When m ≤ r ≤ 4^m, the optimum binary width for a catalog of all feasible
pools lies between ⌈log₂(r^r)⌉ − 18r and ⌈log₂(r^r)⌉ + 6r. The lower
bound counts complete records from a hierarchy of disjoint menus. The
upper bound counts presentations up to gate permutations.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Palette

theorem normalize_count {N d b : ℕ} (hr : 0 < r) (hm : m ≤ r) (hk : r ≤ 64*k)
    (h : (k^2)^d ≤ N * (m+r)^d * 2^b) :
    r^d ≤ N * 2^(13*d+b) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d) hr)
  have hq : r^2 ≤ 2^12 * k^2 := by
    have hv := Nat.pow_le_pow_left hk 2
    rw [Nat.mul_pow] at hv
    exact hv
  have hw : (m+r)^d ≤ 2^d * r^d := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  calc
    r^d * r^d = (r^2)^d := by rw [Nat.pow_two,Nat.mul_pow]
    _ ≤ (2^12 * k^2)^d := Nat.pow_le_pow_left hq _
    _ = 2^(12*d) * (k^2)^d := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ 2^(12*d) * (N * (2^d * r^d) * 2^b) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)))
    _ = _ := by
      rw [show 13*d+b = 12*d + d + b by omega, Nat.pow_add _ (_+_) b, Nat.pow_add]
      ac_rfl

theorem count_large (hm : m ≤ r) (hl : 2^17 ≤ r) (hu : r ≤ 4^m) :
    r^r ≤ Fintype.card (Peak m r) * 2^(18*r) := by
  obtain ⟨t,ht,hmt,ha,hb⟩ := choose_level hl hu
  obtain ⟨hc,hd⟩ := final_layer ht ha hb
  have htree := normalize_count (by omega : 0 < r) hm hb (tree_lower hmt hc hd)
  have hx := Nat.mul_le_mul htree (setup_power ht hb)
  rw [← Nat.pow_add, Nat.sub_add_cancel (show setup t ≤ r by omega),
    Nat.mul_assoc, ← Nat.pow_add] at hx
  exact hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

end Palette

theorem width_large_lower (hm : m ≤ r) (hu : r ≤ 4^m) :
    Nat.clog 2 (r^r) ≤ width m r + 18*r := by
  apply Nat.clog_le_of_le_pow
  rcases le_total (2^17) r with h|h
  · rw [Nat.pow_add]
    exact (Palette.count_large hm h hu).trans (Nat.mul_le_mul_right _
      (Nat.le_pow_clog (by decide) _))
  have hs := Nat.pow_le_pow_left h r
  rw [← Nat.pow_mul] at hs
  exact hs.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem width_large_upper (hm : m ≤ r) :
    width m r ≤ Nat.clog 2 (r^r) + 6*r := by
  rcases Nat.eq_zero_or_pos r with h|h
  · subst r
    exact ((width_le m 0).trans (bits_poly m 0)).trans (by simp)
  apply Nat.clog_le_of_le_pow
  have hr : 0 < r^r := Nat.pow_pos h
  have ht : 4 * letters m r ≤ 2^6 * (r * r) := by
    have hw : m + r ≤ 2 * r := by omega
    have hc := Nat.mul_le_mul hw hw
    rw [Nat.mul_mul_mul_comm 2 r 2 r] at hc
    have := Nat.le_mul_self r
    unfold letters
    omega
  apply Nat.le_of_mul_le_mul_right _ hr
  refine (width_pow_le m r).trans ((Nat.pow_le_pow_left ht r).trans ?_)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]
  rw [← Nat.mul_assoc, Nat.mul_comm (2^(6*r))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))

/-- The additive uncertainty is linear in the budget throughout this range. -/
theorem width_large (hm : m ≤ r) (hu : r ≤ 4^m) :
    Nat.clog 2 (r^r) ≤ width m r + 18*r ∧
    width m r ≤ Nat.clog 2 (r^r) + 6*r :=
  ⟨width_large_lower hm hu, width_large_upper hm⟩

end QGCT.Catalog
