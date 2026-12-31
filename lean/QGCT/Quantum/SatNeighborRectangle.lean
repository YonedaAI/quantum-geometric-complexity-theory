module

public import QGCT.Quantum.SatNeighborTable

/-!
# Weighted adversary rectangles for a single public leaf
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
def rectangle (W : BitString n → BitString n → ℝ) (P Q : Finset (BitString n)) :=
  ∑ x ∈ P, ∑ y ∈ Q, W x y

def energy (p : BitString n → ℝ) (P : Finset (BitString n)) := ∑ x ∈ P, p x ^ 2

lemma energy_nonneg (p : BitString n → ℝ) (P : Finset (BitString n)) :
    0 ≤ energy p P := sum_nonneg fun _ _ => sq_nonneg _

lemma energy_split (p : BitString n → ℝ) (P : Finset (BitString n)) (g : BitString n → Prop) [DecidablePred g] :
    energy p (P.filter g) + energy p (P.filter fun x => ¬ g x) = energy p P :=
  sum_filter_add_sum_filter_not _ _ _

lemma rectangle_split (W : BitString n → BitString n → ℝ) (P Q : Finset (BitString n))
    (g : BitString n → Prop) [DecidablePred g] :
    rectangle W (P.filter g) Q + rectangle W (P.filter fun x => ¬ g x) Q = rectangle W P Q :=
  sum_filter_add_sum_filter_not _ _ _

lemma rectangle_swap (hs : ∀ x y, W x y = W y x) (P Q : Finset (BitString n)) :
    rectangle W P Q = rectangle W Q P := by
  rw [rectangle,sum_comm,rectangle]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hs x y

/-- A leaf separates any opposite pair of subfamilies with weighted
rectangle squared at most the product of the two squared-amplitude sums. -/
def LeafBound (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ) :=
  ∀ (i : Fin n) (P Q : Finset (BitString n)), (∀ x ∈ P, x i = true) →
    (∀ y ∈ Q, y i = false) → rectangle W P Q ^ 2 ≤ energy p P * energy p Q

lemma cauchy (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ)
    (P Q : Finset (BitString n)) (hw : ∀ x y, 0 ≤ W x y)
    (hx : ∀ x ∈ P, (∑ y ∈ Q, W x y) ≤ 1) (hy : ∀ y ∈ Q, (∑ x ∈ P, W x y) ≤ 1) :
    rectangle (fun x y => W x y * (p x * p y)) P Q ^ 2 ≤ energy p P * energy p Q := by
  let u := fun z : BitString n × BitString n => Real.sqrt (W z.1 z.2) * p z.1
  let v := fun z : BitString n × BitString n => Real.sqrt (W z.1 z.2) * p z.2
  have he : rectangle (fun x y => W x y * (p x * p y)) P Q =
      ∑ z ∈ P ×ˢ Q, u z * v z := by
    rw [sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [u,v]
    rw [mul_mul_mul_comm (Real.sqrt (W x y)),← sq,Real.sq_sqrt (hw x y)]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq (P ×ˢ Q) u v).trans (mul_le_mul ?_ ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (energy_nonneg _ _))
  · rw [sum_product]
    refine sum_le_sum fun x h => ?_
    simp only [u,mul_pow,Real.sq_sqrt (hw x _),← sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hx x h)
  rw [sum_product,sum_comm]
  refine sum_le_sum fun y h => ?_
  simp only [v,mul_pow,Real.sq_sqrt (hw _ y),← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (hy y h)

lemma leaf (hw : ∀ x y, 0 ≤ W x y) (hs : ∀ x y, W x y = W y x)
    (hc : ∀ x i, addressIncidence (W x) x id i ≤ 1) (p : BitString n → ℝ) :
    LeafBound (fun x y => W x y * (p x * p y)) p := by
  have h (x : BitString n) (P : Finset (BitString n)) (i : Fin n)
      (he : ∀ y ∈ P, x i ≠ y i) : ∑ y ∈ P, W x y ≤ 1 := by
    apply le_trans _ (hc x i)
    rw [addressIncidence,← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_filter.mpr ⟨mem_univ _,he y hy⟩) (fun y _ _ => hw x y)
  intro i P Q hp hq
  refine cauchy W p P Q hw (fun x hx => h x Q i (fun y hy => by rw [hp _ hx,hq _ hy];decide)) ?_
  intro y hy
  simp only [hs _ y]
  exact h y P i (fun x hx => by rw [hp _ hx,hq _ hy];decide)

end QGCT.Quantum.SatNeighbor
