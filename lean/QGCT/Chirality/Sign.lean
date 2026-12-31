module

public import QGCT.Chirality.Phase

/-!
# A positive family for the signed rotation form costs twice its size
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable (A : Experiment E)

def current (v : E) : ℝ := (⟪v,motion A v⟫_ℂ).im

theorem current_zero : current A 0 = 0 := by simp [current]

theorem reverse (v : E) :
    current A (A.op false v) = -current A v := by
  have hh : ⟪A.op false v,motion A (A.op false v)⟫_ℂ = ⟪motion A v,v⟫_ℂ := by
    change ⟪A.op false v,A.op false (A.op true (A.op false v))⟫_ℂ =
      ⟪A.op false (A.op true v),v⟫_ℂ
    rw [(A.op false).inner_map_map]
    conv_lhs =>
      rw [← (A.op true).inner_map_map,A.twice,← (A.op false).inner_map_map,A.twice]
  rw [current,current,hh,← inner_conj_symm,Complex.conj_im]

variable {I : Type*} [Fintype I] (v : I → E)

def Positive :=
  ∀ a : I → ℂ, a ≠ 0 → 0 < current A (∑ j, a j • v j)

def duplicate (j : Bool × I) : E :=
  if j.1 then A.op false (v j.2) else v j.2

theorem independent (h : Positive A v) : LinearIndependent ℂ (duplicate A v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a he
  let b (t : Bool) := fun j => a (t,j)
  let x (t : Bool) := ∑ j, b t j • v j
  have hh : A.op false (x true) + x false = 0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at he
    simpa [x,b,map_sum,duplicate] using he
  have hz : current A (x false) = -current A (x true) := by
    rw [← reverse,show x false = -(A.op false (x true)) by
      exact eq_neg_of_add_eq_zero_right hh]
    simp [current]
  have hf : b false = 0 := by
    by_contra hn
    have hp : 0 < current A (x false) := h _ hn
    by_cases ht : b true = 0
    · have hx : x true = 0 := by simp [x,ht]
      rw [hx,current_zero] at hz
      linarith
    have ht' : 0 < current A (x true) := h _ ht
    linarith
  have ht : b true = 0 := by
    by_contra hn
    have hp : 0 < current A (x true) := h _ hn
    have hx : x false = 0 := by simp [x,hf]
    rw [hx,current_zero] at hz
    linarith
  rintro ⟨t,j⟩
  cases t <;> [exact congrFun hf j; exact congrFun ht j]

theorem doubled [FiniteDimensional ℂ E] (h : Positive A v) :
    2*Fintype.card I ≤ finrank ℂ E := by
  simpa using (independent A v h).fintype_card_le_finrank

end QGCT.Chirality
