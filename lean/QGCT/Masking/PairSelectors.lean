module

public import QGCT.Masking.ParityDegree

/-!
# Independent choices in disjoint coordinate pairs

Fix a set of tails and choose exactly one first bit at each selected
tail. Pair measurements are quadratic in the independent signs. One
fixed bit of the centered answer is parity on all but one of them.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial Rigidity

namespace Recovery

variable {n : ℕ}

def row (b : BooleanFunction n) (i : BitString n) : BitString (n+1) := Fin.cons (b i) i

theorem row_injective (b : BooleanFunction n) : Function.Injective (row b) := by
  intro i j h
  simpa [row] using congrArg (fun x : BitString (n+1) => Fin.tail x) h

def selector (A : Finset (BitString n)) (b : BooleanFunction n) : BooleanFunction (n+1) :=
  fun x => decide (Fin.tail x ∈ A ∧ x 0 = b (Fin.tail x))

theorem selector_accepting (A : Finset (BitString n)) (b : BooleanFunction n) :
    Quantum.accepting (selector A b) = A.image (row b) := by
  ext x
  simp only [Quantum.accepting,mem_filter,mem_univ,true_and,selector,decide_eq_true_eq,mem_image]
  constructor
  · rintro ⟨hA,hx⟩
    exact ⟨Fin.tail x,hA,by rw [row,← hx,Fin.cons_self_tail]⟩
  rintro ⟨i,hi,rfl⟩
  simp [row,hi]

theorem selector_count (A : Finset (BitString n)) (b : BooleanFunction n) :
    Phase.count (selector A b) = A.card := by
  rw [Phase.count,selector_accepting,card_image_of_injective _ (row_injective _)]

theorem selector_sign (A : Finset (BitString n)) (b : BooleanFunction n) (x : BitString (n+1)) :
    sign (selector A b x) = if Fin.tail x ∈ A then -sign (x 0) * sign (b (Fin.tail x)) else 1 := by
  by_cases h : Fin.tail x ∈ A
  · cases hx : x 0 <;> cases hb : b (Fin.tail x) <;> norm_num [selector,h,hx,hb,sign]
  simp [selector,h,sign]

theorem selector_center_head (A : Finset (BitString n)) (b : BooleanFunction n) :
    sign (center (selector A b) 0) = parity A b := by
  rw [← zs_cast,center_sign,selector_accepting,prod_image (row_injective _).injOn]
  simp [row,parity]

def tailCenter (A : Finset (BitString n)) : BitString n :=
  center (fun i => decide (i ∈ A))

theorem selector_center_tail (A : Finset (BitString n)) (b : BooleanFunction n) (i : Fin n) :
    center (selector A b) i.succ = tailCenter A i := by
  apply zs_injective
  rw [tailCenter,center_sign,center_sign,selector_accepting,prod_image (row_injective _).injOn]
  simp [row,Quantum.accepting]

def outputPoint (A : Finset (BitString n)) (i : BitString n) : BitString (n+1) :=
  Fin.cons false (shift (tailCenter A) i)

theorem centered_selector {A : Finset (BitString n)} {i : BitString n} (hi : i ∈ A)
    (b : BooleanFunction n) :
    sign (centered (selector A b) (outputPoint A i)) = -parity (A.erase i) b := by
  let y := shift (center (selector A b)) (outputPoint A i)
  have hy : Fin.tail y = i := by
    funext j
    change y j.succ = _
    simp [y,shift,outputPoint,selector_center_tail]
  have hh : y 0 = center (selector A b) 0 := by simp [y,shift,outputPoint]
  change sign (selector A b y) = _
  rw [selector_sign,hy,ite_eq_left hi,hh,selector_center_head,parity,← prod_erase_mul _ _ hi]
  have he : sign (b i) * sign (b i) = 1 := by cases b i <;> norm_num [sign]
  rw [neg_mul,mul_assoc,he,mul_one]
  rfl

def selectorPolynomial (A : Finset (BitString n)) (x : BitString (n+1)) :
    MvPolynomial (BitString n) ℝ :=
  if Fin.tail x ∈ A then C (-sign (x 0)) * X (Fin.tail x) else C 1

theorem selectorPolynomial_eval (A : Finset (BitString n)) (b : BooleanFunction n)
    (x : BitString (n+1)) :
    eval (signs b) (selectorPolynomial A x) = sign (selector A b x) := by
  rw [selector_sign,selectorPolynomial]
  split <;> simp [signs]

theorem selectorPolynomial_degree (A : Finset (BitString n)) (x : BitString (n+1)) :
    (selectorPolynomial A x).totalDegree ≤ 1 := by
  rw [selectorPolynomial]
  split
  · exact (totalDegree_mul _ _).trans (by simp)
  simp

def selectorPairs (A : Finset (BitString n)) (v : BitString (n+1)) :
    MvPolynomial (BitString n) ℝ :=
  ∑ a, selectorPolynomial A (shift a (origin (n+1))) * selectorPolynomial A (shift a v)

theorem selectorPairs_eval (A : Finset (BitString n)) (b : BooleanFunction n) :
    eval (signs b) ∘ selectorPairs A = pairMeasurement (selector A b) := by
  funext v
  simp [selectorPairs,selectorPolynomial_eval,pairMeasurement,moment,Fin.prod_univ_two]

theorem selectorPairs_degree (A : Finset (BitString n)) (v : BitString (n+1)) :
    (selectorPairs A v).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro a _
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add (selectorPolynomial_degree _ _) (selectorPolynomial_degree _ _))

end Recovery

end QGCT.Masking
