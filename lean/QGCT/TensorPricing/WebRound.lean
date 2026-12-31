module

public import QGCT.TensorPricing.WebCuts

/-!
# Round three real coordinates to a separating partition

As the threshold varies we choose the first and the last active colour.
We pay for changes in the three membership indicators, and once more
for the change between a nonempty set and the empty set. The exact
finite coarea formula makes this an inequality on the input functions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open Real (log)

namespace QGCT.TensorPricing
open Coarea Triangle

namespace Rounding

abbrev Signal := Fin 3 → ℝ
def low (x : Signal) := min (x 0) (min (x 1) (x 2))

theorem low_le (x : Signal) (i : Fin 3) : low x ≤ x i := by
  fin_cases i <;> simp [low]

theorem low_nonneg {x : Signal} (hx : ∀ i, 0 ≤ x i) : 0 ≤ low x :=
  le_min (hx _) (le_min (hx _) (hx _))

theorem low_lip {x y : Signal} {d : ℝ} (h : ∀ i, |x i-y i| ≤ d) :
    |low x-low y| ≤ d :=
  (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (h 0) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (h 1) (h 2))))

def start (a b c : Bool) : Fin 3 := if a then 0 else if b then 1 else if c then 2 else 0

def finish (a b c : Bool) : Fin 3 := if c then 2 else if b then 1 else if a then 0 else 0

def hits {X : Type*} [DecidableEq X] (a b : X) : ℕ := if a ≠ b then 1 else 0

theorem change :
    ∀ a b c d e f : Bool,
    hits (start a b c) (start d e f) + hits (finish a b c) (finish d e f) ≤
      hits a d + hits b e + hits c f + hits (a || b || c) (d || e || f) := by decide

def first (x : Signal) (t : ℝ) :=
  start (decide (x 0 < t)) (decide (x 1 < t)) (decide (x 2 < t))

def last (x : Signal) (t : ℝ) :=
  finish (decide (x 0 < t)) (decide (x 1 < t)) (decide (x 2 < t))

theorem low_decide (x : Signal) (t : ℝ) :
    decide (low x < t) = (decide (x 0 < t) || decide (x 1 < t) || decide (x 2 < t)) := by
  simp [low, min_lt_iff, Bool.or_assoc]

theorem unique_colour (x : Signal) (t : ℝ) (i : Fin 3)
    (h : ∀ j, x j < t ↔ i = j) : first x t = i ∧ last x t = i := by
  fin_cases i <;> simp [first,last,start,finish,h]

def flag {X : Type*} [DecidableEq X] (a b : X) : ℝ := if a ≠ b then 1 else 0

theorem flag_cast {X : Type*} [DecidableEq X] (a b : X) : (hits a b : ℝ) = flag a b := by
  simp [hits,flag]

def diff (x y t : ℝ) : ℝ := flag (decide (x < t)) (decide (y < t))

theorem pair_change (x y : Signal) (t : ℝ) :
    flag (first x t) (first y t) + flag (last x t) (last y t) ≤
      (∑ i, diff (x i) (y i) t) + diff (low x) (low y) t := by
  rw [Fin.sum_univ_three]
  simp only [diff,first,last,low_decide,← flag_cast]
  exact_mod_cast change _ _ _ _ _ _

variable {T : Finset ℝ}

def grid (T : Finset ℝ) (z : ℝ) : Prop := z = 0 ∨ z ∈ T

theorem diff_sum (ht : ∀ t ∈ T, 0 < t) {x y : ℝ} (hx : grid T x) (hy : grid T y) :
    ∑ t ∈ T, gap T t * diff x y t = |x - y| := by
  rw [edge_expansion ht hx hy]
  refine sum_congr rfl fun t _ => ?_
  unfold diff flag
  split <;> simp

def penalty (x y : Signal) : ℝ :=
  (∑ i, |x i - y i|) + |low x - low y|

theorem round_edge (ht : ∀ t ∈ T, 0 < t) {x y : Signal}
    (hx : ∀ i, grid T (x i)) (hy : ∀ i, grid T (y i))
    (hx' : grid T (low x)) (hy' : grid T (low y)) :
    (∑ t ∈ T, gap T t * (flag (first x t) (first y t) + flag (last x t) (last y t))) ≤
      penalty x y := by
  refine (sum_le_sum fun t h => mul_le_mul_of_nonneg_left (pair_change x y t)
    (gap_pos T (ht t h)).le).trans_eq ?_
  simp only [mul_add, sum_add_distrib, Finset.mul_sum]
  rw [sum_comm, diff_sum ht hx' hy']
  exact congrArg (· + |low x-low y|) (sum_congr rfl fun i _ => diff_sum ht (hx i) (hy i))

end Rounding

namespace Web

open Rounding

variable {V E K : Type*} {r : ℕ} [Fintype V] [Fintype E] [DecidableEq E] [Field K]
    {W : Web V E K r}

theorem Diagonal.round (h : W.Diagonal) (hr : 0 < r)
    (b : V → Signal) {u : ℝ} (hu : 0 < u) (hb : ∀ v i, 0 ≤ b v i ∧ b v i ≤ u)
    (hm : ∀ i j, b (W.mark i) j = if i = j then 0 else u) :
    2*u*minUnitCost K r ≤
      ∑ e, penalty (b (W.src e)) (b (W.dst e)) * log (W.dim e) := by
  let T := insert u (levels (fun x : V × Fin 3 => b x.1 x.2) ∪ levels (fun v => low (b v)))
  have ht : ∀ t ∈ T, 0 < t := by
    intro t h'
    rcases mem_insert.mp h' with he|h'
    · exact he.symm ▸ hu
    exact (mem_union.mp h').elim (level_pos _ t) (level_pos _ t)
  have ht' : ∀ t ∈ T, t ≤ u := by
    intro t h'
    rcases mem_insert.mp h' with he|h'
    · exact he.le
    rcases mem_union.mp h' with h'|h'
    · exact levels_le (fun x : V × Fin 3 => b x.1 x.2) (fun x => (hb x.1 x.2).2) t h'
    exact levels_le _ (fun v => (low_le (b v) 0).trans (hb v 0).2) t h'
  have hsum : ∑ t ∈ T, gap T t = u := by
    have e := level_expansion ht (x := u) (Or.inr (mem_insert_self _ _))
    exact (sum_congr rfl (fun t h' => (ite_eq_left (ht' t h')).symm)).trans e
  have hs (t : ℝ) (h' : t ∈ T) :
      W.Separates (fun v => first (b v) t) ∧ W.Separates (fun v => last (b v) t) := by
    have he (i : Fin 3) : first (b (W.mark i)) t = i ∧ last (b (W.mark i)) t = i := by
      apply unique_colour
      intro j
      by_cases hi : i = j <;> simp [hm, hi, ht t h', (ht' t h').not_gt]
    exact ⟨fun i => (he i).1, fun i => (he i).2⟩
  have hg (v : V) (i : Fin 3) : grid T (b v i) := by
    exact (mem_levels (fun x : V × Fin 3 => b x.1 x.2)
      (fun x => (hb x.1 x.2).1) (v,i)).imp_right fun hx =>
        mem_insert_of_mem (mem_union_left _ hx)
  have hg' (v : V) : grid T (low (b v)) := by
    exact (mem_levels (fun v => low (b v))
      (fun v => low_nonneg (fun i => (hb v i).1)) v).imp_right fun hx =>
        mem_insert_of_mem (mem_union_right _ hx)
  calc
    _ = ∑ t ∈ T, gap T t * (minUnitCost K r + minUnitCost K r) := by
      rw [← sum_mul, hsum]; ring
    _ ≤ ∑ t ∈ T, gap T t * (W.crossing (fun v => first (b v) t) +
        W.crossing (fun v => last (b v) t)) :=
      sum_le_sum fun t h' => mul_le_mul_of_nonneg_left
        (add_le_add (h.multiway hr (hs t h').1) (h.multiway hr (hs t h').2))
        (gap_pos _ (ht t h')).le
    _ ≤ _ := by
      simp only [crossing, ← sum_add_distrib, ← add_mul, Finset.mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun e _ => ?_
      simp only [← mul_assoc, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (round_edge ht (hg _) (hg _) (hg' _) (hg' _))
        (Real.log_natCast_nonneg _)

end Web
end QGCT.TensorPricing
