module

public import QGCT.Factorization.Dyadic
public import QGCT.Prefix.Stability

/-!
# An exact logarithmic scale for approximate Hilbert factorization of cutoff tables
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Factorization

/-- Number of visible threshold values at or below a row. -/
def rowNumber (i : ℕ) := ((seen D c m).filter (· ≤ i)).card

theorem rowNumber_le (i : ℕ) : rowNumber D c m i ≤ (seen D c m).card :=
  Finset.card_filter_le _ _

theorem compare_number {a : ℕ} (ha : a ∈ seen D c m) (i : ℕ) :
    rowNumber D c m a ≤ rowNumber D c m i ↔ a ≤ i := by
  constructor
  · contrapose!
    intro h
    apply Finset.card_lt_card
    refine ⟨(fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans h.le⟩), ?_⟩
    intro hi
    exact h.not_ge (mem_filter.mp (hi (mem_filter.mpr ⟨ha,le_rfl⟩))).2
  intro h
  exact card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans h⟩)

theorem grid_budget {k : ℕ} (hk : (seen D c m).card < 2^k) :
    Budget (grid D c m ℝ) ((k:ℝ)+1) := by
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := dyadic k
  have hh (i : ℕ) := (rowNumber_le D c m i).trans_lt hk
  refine ⟨S,f,fun i => x (rowNumber D c m i.val),
    fun j => if cutoff D j.val ≤ c then y (rowNumber D c m (cutoff D j.val)) else 0,
    ?_, fun i => hx _ (hh _),?_⟩
  · intro i j
    dsimp only
    rw [entry]
    by_cases hj : cutoff D j.val ≤ c
    · rw [ite_eq_left hj]
      have h := (mem_seen D c m).mpr ⟨⟨j.val, Nat.le_of_lt_succ j.isLt,rfl⟩,hj⟩
      simp only [hxy _ (hh _) _ (hh _), compare_number D c m h]
    · rw [ite_eq_right hj,ite_eq_right (fun he => hj (he.trans (Nat.le_of_lt_succ i.isLt))),inner_zero_right]
  intro j
  dsimp only
  split
  · exact hy _ (hh _)
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  positivity

theorem grid_obstruction {B ε : ℝ} {A : Matrix (Fin (c+1)) (Fin (m+1)) ℝ}
    (ha : Accurate ε (grid D c m ℝ) A) (hb : Budget A B)
    {d k : ℕ} (hd : 2*ε < d*(1/2-ε)) (hk : radix d ^ k ≤ (seen D c m).card) :
    k*(1/2-ε) ≤ 8*B := by
  obtain ⟨r,s,h⟩ := triangular D c m ℝ
  refine minor hb r s ?_ hd (by linarith) (by simpa using hk)
  intro i j hij
  have hlo := ha (r i) (s j)
  have hhi := ha (r j) (s i)
  rw [h,ite_eq_right hij.not_ge,sub_zero] at hlo
  rw [h,ite_eq_left hij.le,abs_le] at hhi
  exact ⟨hlo,by linarith⟩
end QGCT.Prefix
