module

public import QGCT.Submodular.Abundance
public import Mathlib.Data.Nat.Sqrt

/-!
# Near-square-root scores, with an explicit exceptional set
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset

namespace QGCT.Balance

/-- The number of non-free functions retained before saturation. -/
def width (n : ℕ) := Nat.sqrt (2^n / (2*(n+10)))

/-- Integer units per gate. -/
def budget (n : ℕ) := (n+10) * (2*width n+1)

theorem budget_pos (n : ℕ) : 0 < budget n := by unfold budget; positivity

theorem width_iff {n m : ℕ} : m ≤ width n ↔ m*m*(2*(n+10)) ≤ 2^n := by
  rw [width, Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]

theorem width_lower {n : ℕ} (hn : 10 ≤ n) : 4 ≤ width n := by
  rw [width_iff]
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem width_upper (n : ℕ) : (n+10) * (width n)^2 ≤ 2^n / 2 := by
  rw [Nat.le_div_iff_mul_le (by decide)]
  linarith only [width_iff.mp (le_refl (width n))]

theorem square_le_pow {n : ℕ} (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

theorem branch_width {n : ℕ} (hn : 4 ≤ n) : 160 * (width n + n)^2 ≤ 2^(n+10) := by
  have h₁ := (Nat.le_mul_of_pos_left _ (show 0 < n+10 by omega)).trans (width_upper n)
  have h₂ := h₁.trans (Nat.div_le_self _ 2)
  have h₃ : (width n + n)^2 ≤ 4 * 2^n := by
    nlinarith only [h₂, square_le_pow hn, sq_nonneg ((width n:ℤ)-n)]
  rw [pow_add]
  linarith only [h₃,Nat.zero_le (2^n)]

/-- A single price works simultaneously for all but at most
n + 2^(2^n/2) truth tables. The score is measured in units of budget n. -/
theorem near_sqrt {n : ℕ} (hn : 10 ≤ n) :
    ∃ p : SubmodPrice n (budget n),
      (univ.filter fun f => 4*p.value {f} < width n * budget n).card ≤
        n + 2^(2^n / 2) := by
  obtain ⟨p,hp⟩ := abundance n (width_lower hn) (by omega : 1 ≤ n+10)
    (branch_width (by omega))
  exact ⟨p, hp.trans (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) (width_upper n)) _)⟩

theorem exceptional_lt {n : ℕ} (hn : 4 ≤ n) :
    n + 2^(2^n / 2) < (univ : Finset (BooleanFunction n)).card := by
  simp only [card_univ, BooleanFunction, BitString, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  have h₁ : n ≤ 2^n / 2 := by
    have := square_le_pow hn
    have hh : 2*n ≤ n^2 := by nlinarith
    omega
  have h₂ : n < 2^(2^n / 2) := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) h₁)
  have h₃ : 2^(2^n / 2+1) ≤ 2^(2^n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h₃
  omega

theorem large_example {n : ℕ} (hn : 10 ≤ n) :
    ∃ (p : SubmodPrice n (budget n)) (f : BooleanFunction n),
      width n * budget n ≤ 4*p.value {f} := by
  obtain ⟨p,hp⟩ := near_sqrt hn
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card (hp.trans_lt (exceptional_lt (by omega)))
  exact ⟨p, f, le_of_not_gt fun h => hf (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

end QGCT.Balance
