module

public import QGCT.Factorization.Bound

/-!
# A matching logarithmic budget by bisecting the ordered alphabet
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {S : Type} [Fintype S]

abbrev Hilb (S : Type) := EuclideanSpace ℝ S

def glue (a : ℝ) (u v : Hilb S) : Hilb (Option (S ⊕ S)) :=
  WithLp.toLp 2 fun index => match index with
    | none => a
    | some (.inl i) => u i
    | some (.inr i) => v i

theorem dot (a b : ℝ) (u v w z : Hilb S) :
    ⟪glue a u v,glue b w z⟫ = a*b + (⟪u,w⟫ + ⟪v,z⟫) := by
  rw [PiLp.inner_apply,Fintype.sum_option,Fintype.sum_sum_type,
    PiLp.inner_apply,PiLp.inner_apply]
  simp [glue,mul_comm]

theorem glue_sq (a : ℝ) (u v : Hilb S) :
    ‖glue a u v‖^2 = a^2 + (‖u‖^2 + ‖v‖^2) := by
  rw [←real_inner_self_eq_norm_sq,dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,sq a]

/-- Realize comparison on a domain of size 2^k. At each split only a larger
row paired with a smaller column contributes in the new coordinate. -/
theorem dyadic (k : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (x y : ℕ → Hilb T),
      (∀ i < 2^k, ∀ j < 2^k, ⟪x i,y j⟫ = if j ≤ i then 1 else 0) ∧
      (∀ i < 2^k, ‖x i‖^2 ≤ (k:ℝ)+1) ∧ (∀ j < 2^k, ‖y j‖^2 ≤ (k:ℝ)+1) := by
  induction k with
  | zero =>
    let e : Hilb Unit := EuclideanSpace.single () 1
    refine ⟨Unit,inferInstance,fun _ => e,fun _ => e,?_,?_,?_⟩
    · intro i hi j hj
      rw [ite_eq_left (by omega),real_inner_self_eq_norm_sq]
      simp [e]
    · simp [e]
    simp [e]
  | succ k ih =>
    obtain ⟨T,f,x,y,hxy,hx,hy⟩ := ih
    let n := 2^k
    let X (i : ℕ) := if i < n then glue 0 (x i) 0 else glue 1 0 (x (i-n))
    let Y (j : ℕ) := if j < n then glue 1 (y j) 0 else glue 0 0 (y (j-n))
    rw [pow_succ]
    refine ⟨_,inferInstance,X,Y,?_,?_,?_⟩
    · intro i hi j hj
      change i < n*2 at hi
      change j < n*2 at hj
      by_cases h : i < n <;> by_cases h' : j < n
      · simp [X,Y,h,h',dot,hxy i h j h']
      · simp [X,Y,h,h',dot,show ¬j ≤ i by omega]
      · simp [X,Y,h,h',dot,show j ≤ i by omega]
      · simp [X,Y,h,h',dot,hxy (i-n) (by change i-n < n; omega) (j-n)
          (by change j-n < n; omega),show (j-n ≤ i-n) ↔ (j ≤ i) by omega]
    · intro i hi
      change i < n*2 at hi
      by_cases h : i < n
      · simp [X,h,glue_sq]
        linarith [hx i h]
      · simp [X,h,glue_sq]
        linarith [hx (i-n) (by change i-n < n; omega)]
    intro j hj
    change j < n*2 at hj
    by_cases h : j < n
    · simp [Y,h,glue_sq]
      linarith [hy j h]
    · simp [Y,h,glue_sq]
      linarith [hy (j-n) (by change j-n < n; omega)]
end QGCT.Factorization
