module

public import QGCT.Quantum.SatNeighborWeighted

/-!
# Controlling a query to an arbitrary low-cost signal
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {n L : ℕ} {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
    {P Q : Finset (BitString n)}
/-- A weighted sum over pairs separated by the Boolean response. -/
def crossing (W : BitString n → BitString n → ℝ) (g : BooleanFunction n)
    (P : Finset (BitString n)) :=
  ∑ x ∈ P, ∑ y ∈ P, if g x ≠ g y then W x y else 0

lemma crossing_split (hs : ∀ x y, W x y = W y x) (g : BooleanFunction n)
    (P : Finset (BitString n)) : crossing W g P =
      2 * rectangle W (P.filter fun x => g x = true) (P.filter fun x => ¬ g x = true) := by
  rw [two_mul,rectangle_swap hs (P.filter fun x => g x = true)]
  conv_rhs => arg 2; rw [rectangle_swap hs]
  simp only [rectangle,sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases g x <;> simp

lemma crossing_bound (hs : ∀ x y, W x y = W y x) (hl : LeafBound W p)
    (g : BooleanFunction n) (F : Formula signature n)
    (hf : ∀ x ∈ P, F.eval interpretation x = g x) {l : ℕ} (hlf : F.leafSize ≤ l) :
    crossing W g P ≤ Real.sqrt l * energy p P := by
  let A := P.filter fun x => g x = true
  let B := P.filter fun x => ¬ g x = true
  have h := certify (P:=A) (Q:=B) hs hl F
    (fun x h => (hf x (mem_filter.mp h).1).trans (mem_filter.mp h).2)
    (fun y h => (hf y (mem_filter.mp h).1).trans
      (Bool.eq_false_of_not_eq_true (mem_filter.mp h).2))
  have hk := le_trans h (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlf)
    (mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _)))
  have he : energy p A + energy p B = energy p P := energy_split _ _ _
  rw [crossing_split hs,← he]
  refine le_trans (le_abs_self _) ((sq_le_sq.mp ?_).trans_eq (abs_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)))))
  rw [mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg _)]
  change 2 ^ 2 * rectangle W A B ^ 2 ≤ _
  nlinarith only [hk,mul_nonneg (Nat.cast_nonneg (α:=ℝ) l)
    (sq_nonneg (energy p A - energy p B))]

variable {I : Type} [Fintype I] {θ : BitString n → I}

lemma crossing_fibers (g : BooleanFunction n) (he : ∀ x y, W x y ≠ 0 → θ x = θ y) :
    crossing W g univ = ∑ i, crossing W g (block θ i) := by
  rw [crossing,← sum_fiberwise univ θ]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
  symm
  refine sum_subset (subset_univ _) fun y _ hy => ?_
  have h : W x y = 0 := by
    by_contra h
    exact hy (mem_block.mpr ((he _ _ h).symm.trans (mem_filter.mp hx).2))
  simp [h]

def Signals (θ : BitString n → I) (g : BooleanFunction n) (l : I → ℕ) :=
  ∀ i, ∃ F : Formula signature n, F.leafSize ≤ l i ∧
    ∀ x ∈ block θ i, F.eval interpretation x = g x

lemma weighted_signal (hw : ∀ x y, 0 ≤ W x y) (hs : ∀ x y, W x y = W y x)
    (hc : ∀ x i, addressIncidence (W x) x id i ≤ 1)
    (he : ∀ x y, W x y ≠ 0 → θ x = θ y) (p : BitString n → ℝ)
    {g : BooleanFunction n} {l : I → ℕ} (hg : Signals θ g l) :
    crossing (fun x y => W x y * (p x * p y)) g univ ≤
      ∑ x, Real.sqrt (l (θ x)) * p x ^ 2 := by
  rw [crossing_fibers (θ:=θ) g (fun x y h => he x y (left_ne_zero_of_mul h)),
    ← sum_fiberwise univ θ]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨F,hF,hx⟩ := hg i
  have ht (x y) : W x y * (p x * p y) = W y x * (p y * p x) := by
    rw [hs x y,mul_comm (p x)]
  refine (crossing_bound ht (leaf hw hs hc p) g F hx hF).trans_eq ?_
  rw [energy,mul_sum]
  exact sum_congr rfl fun x h => by rw [mem_block.mp h]

end QGCT.Quantum.SatNeighbor
