module

public import QGCT.Uniform.Directed
public import QGCT.GeometricComplexity.EquationDegree

/-!
# Finite realizations of one word's normalized witness measurement

The distribution is uniform after conditioning on the marker or an
accepting copy. An additional unused row reserves one larger orbit for
the minimum-degree experiment. Nothing here makes state preparation,
a rank calculation or the evaluation of a polynomial efficient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Finset Matrix
open QGCT QGCT.Phase QGCT.Quantum QGCT.GeometricComplexity.Orbit
open scoped Classical

namespace QGCT.Uniform.Fiber

variable {W : Type} [Fintype W] (f : W → Bool)

/-- Physical basis with a marker and every accepted label. -/
abbrev Active := Option {w // f w = true}

theorem size : Fintype.card (Active f) = count f + 1 := by
  simp [Active,Fintype.card_subtype,count,accepting]

theorem nonmarker : count (fun u : Active f => u.isSome) = count f := by
  unfold count accepting
  rw [Finset.card_filter,Fintype.sum_option]
  simp [-Finset.sum_boole,Fintype.card_subtype,Finset.card_filter]

theorem probability :
    born (fun u : Active f => u.isSome) = (count f:ℝ) / ((count f:ℝ)+1) := by
  rw [born_eq,size,nonmarker]
  push_cast
  rfl

/-- Two ordinary Born probabilities before conditioning. -/
def clicks (u : Option W) : Bool := u.elim false f
def keep (u : Option W) : Bool := u.elim true f

theorem sum_count : count f = ∑ w, (f w).toNat := by
  rw [count,accepting,Finset.card_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  cases h : f w <;> simp

theorem clicks_count : count (clicks f) = count f := by
  simp [sum_count,Fintype.sum_option,clicks]

theorem keep_count : count (keep f) = count f + 1 := by
  simp [sum_count,Fintype.sum_option,keep,add_comm]

theorem kept : 0 < born (keep f) := by
  rw [born_eq,keep_count]
  positivity

theorem conditioned : born (clicks f) / born (keep f) = (count f:ℝ) / ((count f:ℝ)+1) := by
  rw [born_eq,born_eq,keep_count,clicks_count,Nat.cast_add,Nat.cast_one,div_div_div_cancel_right₀]
  positivity

def carrier := pointed (clicks f)
def full := pointed (fun _ : Option W => true)

theorem rank : (carrier f).rank = count f + 1 := by rw [carrier,rank_pointed,clicks_count]

def degrees : Set ℕ :=
  {d | ∃ p, Separates {carrier f} (full (W := W)) p ∧ p.totalDegree = d}

theorem degree : IsLeast (degrees f) (count f + 2) := by
  have ho : (full (W := W)) ∉ hull {carrier f} := by
    apply (pointed_outside _ _).mpr
    rintro _ rfl
    rw [rank,rank_pointed]
    have hc : count f ≤ Fintype.card W := card_filter_le _ _
    simp only [count,accepting,filter_true,card_univ,Fintype.card_option] at *
    omega
  have he := least_degree (fun _ : Option W => true) (Set.mem_singleton (carrier f))
    (by rintro _ rfl; exact le_rfl) ho
  rw [rank] at he
  exact he

theorem price :
    TensorPricing.twoSitePrice (0:ℝ) 1 (carrier f) = TensorPricing.bits (count f + 1) := by
  simp [TensorPricing.twoSitePrice,rank,Real.dist_eq]

/-- A sign-fixed phase. Each inactive label contributes one plus and one minus. -/
def bipolar (w : W × Bool) := w.2 || f w.1

theorem tone : (matrix (bipolar f)).trace = -2*(count f:ℂ) := by
  rw [matrix,trace_diagonal,Fintype.sum_prod_type,count,accepting,Finset.card_filter]
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_bool]
  cases h : f w <;> norm_num [bipolar,h]

end QGCT.Uniform.Fiber

namespace QGCT.Description

abbrev Labels (D : Description) (x : List Bool) := BitString x.length × D.Witness x

def copies (D : Description) (x : List Bool) (w : D.Labels x) := D.test x w.2

theorem copies_count (D : Description) (x : List Bool) :
    count (D.copies x) = 2^x.length * D.multiplicity x := by
  rw [multiplicity,Uniform.Fiber.sum_count,Uniform.Fiber.sum_count,Fintype.sum_prod_type]
  simp [copies,BitString]

theorem signal_copies (D : Description) (x : List Bool) :
    D.signal.reading.value x =
    (count (D.copies x):ℝ) / ((count (D.copies x):ℝ)+1) := by
  rw [D.copies_count,D.signal_value]

end QGCT.Description
