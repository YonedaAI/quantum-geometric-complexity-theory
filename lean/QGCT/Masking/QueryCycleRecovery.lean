module

public import QGCT.Masking.QueryCycleRank

/-!
# Pointwise bounds from all positive cycle counts

Membership in the row family for every tuple controls the original
function by integrating its coordinate differences. This works for
gates and for maximum submodular price at the respective counting
orders. No compatibility of the individual reference rows is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Cycles

variable {n c q s : ℕ} {x : BooleanFunction n}

def bound (n c s : ℕ) := 1+n*(2*(1+c*(n+s+4))+10)

theorem gate_rows {r : ℕ} (hc : 0 < c) (hh : ∀ a, size (row x c a) ≤ r) :
    size x ≤ 1+n*(2*r+10) := by
  have hi (i : Fin n) : size (Pairs.axis x i) + 6 ≤ 2*r+10 := by
    obtain ⟨a,b,he⟩ := row_axis x hc i
    rw [he]
    have he' : size (Noise.combine (row x c a) (row x c b)) ≤
        size (row x c a) + size (row x c b) + 4 := Boolean.complexity_xor_le _ _
    have := hh a
    have := hh b
    omega
  apply (Pairs.integrate x).1.trans
  exact Nat.add_le_add_left (by simpa using (sum_le_sum (s := univ) fun i _ => hi i)) _

theorem price_rows {r : ℕ} (hc : 0 < c) (hh : ∀ a, Pairs.score (row x c a) ≤ r) :
    batchSize x ≤ 1+n*(2*r+10) := by
  have hi (i : Fin n) :
      Pairs.score (Pairs.axis x i) + 6 ≤ 2*(r:ℝ)+10 := by
    obtain ⟨a,b,he⟩ := row_axis x hc i
    rw [he]
    have he' : Pairs.score (Noise.combine (row x c a) (row x c b)) ≤
        Pairs.score (row x c a) + Pairs.score (row x c b) + 4 := Noise.combine_price _ _
    linarith only [he',hh a,hh b]
  apply Nat.ceil_le.mpr
  apply (Pairs.integrate x).2.trans
  push_cast
  exact add_le_add_right (by simpa [mul_add] using (sum_le_sum (s := univ) fun i _ => hi i)) _

theorem gate (hc : 0 < c) (hq : resolution n c (circuitBits n s) ≤ q)
    (h : ¬ Gains (Table.circuits n s) c q x) : size x ≤ bound n c s := by
  have hh (a) : size (row x c a) ≤ 1+c*(n+s+4) := by
    have hy : row x c a ∈ family (Table.circuits n s) c := Classical.byContradiction
      fun he => h ((Gains.complete (Table.circuits_card ..) hq).mpr ⟨a,he⟩)
    obtain ⟨y,hy,u,he⟩ := mem_family.mp hy
    rw [← he]
    exact (row_bounds _ _).1 ((Table.in_circuits _).mp hy)
  exact gate_rows hc hh

theorem price (hc : 0 < c) (hq : resolution n c (classExponent n s) ≤ q)
    (h : ¬ Gains (Table.prices n s) c q x) : batchSize x ≤ bound n c s := by
  have hh (a) : Pairs.score (row x c a) ≤ 1+(c:ℝ)*(n+s+4) := by
    have hy : row x c a ∈ family (Table.prices n s) c := Classical.byContradiction
      fun he => h ((Gains.complete (Table.prices_card ..) hq).mpr ⟨a,he⟩)
    obtain ⟨y,hy,u,he⟩ := mem_family.mp hy
    rw [← he]
    exact (row_bounds (s := s) y u).2 ((Table.in_prices _).mp hy)
  exact price_rows (r := 1+c*(n+s+4)) hc (fun a => by push_cast; exact hh a)

theorem Gains.gate_lower (h : Gains (Table.circuits n s) c q x) : s < size x :=
  lt_of_not_ge fun he => h.out ((Table.in_circuits _).mpr he)

theorem Gains.price_lower (h : Gains (Table.prices n s) c q x) : s < batchSize x :=
  Nat.lt_ceil.mpr (lt_of_not_ge fun he => h.out ((Table.in_prices _).mpr he))

end Coherent.Cycles

end QGCT.Masking
