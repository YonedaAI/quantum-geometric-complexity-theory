module

public import QGCT.Gap.Triangle

/-!
# The seven-input candidate for a strict singleton gap

Inputs zero to two are the three data bits. Inputs three to five are
their corresponding selectors, and input six is the common bit. Each
selector is conjoined with the disjunction omitting the corresponding
data bit, and the three results are disjoined.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n : ℕ} {z a b c u v w : BooleanFunction n}

def selectThree (u v w A B C : BooleanFunction n) :=
  joinBit (joinBit (meetBit u A) (meetBit v B)) (meetBit w C)

theorem selector_build (hu : u ∈ inputs n) (hv : v ∈ inputs n) (hw : w ∈ inputs n)
    (A B C : BooleanFunction n) :
    Build {A,B,C} {selectThree u v w A B C} 5 := by
  let S : Pool n := {A,B,C}
  let T := insert (meetBit u A) S
  let U := insert (meetBit v B) T
  let V := insert (meetBit w C) U
  let W := insert (joinBit (meetBit u A) (meetBit v B)) V
  have h₁ : Build S T 1 := build_and (Or.inr hu) (Or.inl (by simp [S]))
  have h₂ : Build T U 1 := build_and (Or.inr hv) (Or.inl (by simp [T, S]))
  have h₃ : Build U V 1 := build_and (Or.inr hw) (Or.inl (by simp [U, T, S]))
  have h₄ : Build V W 1 := build_or (Or.inl (by simp [V, U, T])) (Or.inl (by simp [V, U]))
  have h₅ : Build W (insert (selectThree u v w A B C) W) 1 :=
    build_or (Or.inl (Set.mem_insert _ _)) (Or.inl (by simp [W, V]))
  exact ((((h₁.thenBuild h₂).thenBuild h₃).thenBuild h₄).thenBuild h₅).keep
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

def input (i : Fin 7) : BooleanFunction 7 := fun x => x i

theorem input_mem (i : Fin 7) : input i ∈ inputs 7 := ⟨i, rfl⟩

def seven : BooleanFunction 7 :=
  selectThree (input 3) (input 4) (input 5)
    (triple (input 6) (input 1) (input 2))
    (triple (input 6) (input 0) (input 2))
    (triple (input 6) (input 0) (input 1))

theorem seven_apply (x : BitString 7) :
    seven x = ((x 3 && (x 6 || x 1 || x 2)) || (x 4 && (x 6 || x 0 || x 2)) ||
      (x 5 && (x 6 || x 0 || x 1))) := rfl

def sevenAux := triangle (input 6) (input 0) (input 1) (input 2)

theorem seven_finish : Build sevenAux {seven} 5 :=
  selector_build (input_mem 3) (input_mem 4) (input_mem 5) _ _ _

theorem seven_upper : complexity interpretation (single seven) ≤ 10 := by
  rw [← singleton_cost_one, batchCost_one]
  exact ((triangle_build (input_mem 6) (input_mem 0) (input_mem 1) (input_mem 2)).thenBuild
    seven_finish).bound

theorem seven_batch : batchCost {seven} 2 ≤ 19 :=
  finish_pair (triangle_pair (input_mem 6) (input_mem 0) (input_mem 1) (input_mem 2)) seven_finish

theorem seven_price : maximumPrice {seven} ≤ 19 / 2 := by
  have h : (batchCost {seven} 2 : ℝ) ≤ 19 := by exact_mod_cast seven_batch
  linarith only [h, two_pool_price {seven}]

end QGCT.Gap
