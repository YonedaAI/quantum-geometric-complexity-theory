module

public import QGCT.Blocks.Words

/-!
# Two involutions and their central anticommutator

The order-six clock and its third power have the same affine span
with the identity. The two generating pairs have identical filtrations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion Module

namespace QGCT.Blocks

def J : Chain := fun _ => tick ^ 3
def T : Chain := fun _ => tick
def B (x : ℕ → ℝ) : Chain := fun i => reflect (x i)
def Z (x : ℕ → ℝ) : Chain := fun i => (x i : ℂ) • (1 : Spin)
def spins (x : ℕ → ℝ) : Pair := fun b => if b then B x else J
def clocks (x : ℕ → ℝ) : Pair := fun b => if b then B x else T

theorem square : J * J = 1 := by
  funext i
  change tick ^ 3 * tick ^ 3 = 1
  rw [← pow_add]
  exact tick_return

variable (x : ℕ → ℝ)

theorem square_B (h : ∀ i, |x i| < 1) : B x * B x = 1 := by
  funext i
  exact (pow_two _).symm.trans (reflect_two (h i).le)

theorem clifford : J * B x + B x * J = (2 : ℂ) • Z x := by
  funext i
  change tick ^ 3 * reflect (x i) + reflect (x i) * tick ^ 3 =
      (2 : ℂ) • (x i : ℂ) • (1 : Spin)
  rw [third,reflect,mul_fin_two,mul_fin_two,one_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem central (A : Chain) : Z x * A = A * Z x := by
  funext i
  simp [Z]

theorem shift_T : T = ((1+phase)/2) • (1 : Chain) + ((1-phase)/2) • J := by
  funext i
  change tick = ((1+phase)/2) • (1 : Spin) + ((1-phase)/2) • tick ^ 3
  rw [third,tick,one_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem shift_J : J = (2*phase) • (T - ((1+phase)/2) • (1 : Chain)) := by
  rw [shift_T,add_sub_cancel_left,smul_smul,show 2*phase*((1-phase)/2) = 1 by
    linear_combination unit_factor,one_smul]

theorem same_words (L : ℕ) : words (clocks x) L = words (spins x) L := by
  apply le_antisymm <;> apply replace_letters <;> intro b
  · cases b
    · change T ∈ _
      rw [shift_T]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (empty _ _))
        (Submodule.smul_mem _ _ (single_letter (spins x) false))
    exact single_letter (spins x) true
  cases b
  · change J ∈ _
    rw [shift_J]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (single_letter (clocks x) false)
      (Submodule.smul_mem _ _ (empty _ _)))
  exact single_letter (clocks x) true

theorem marked_J : J ∈ words (spins x) 1 := single_letter (spins x) false
theorem marked_B : B x ∈ words (spins x) 1 := single_letter (spins x) true

theorem marked_Z : Z x ∈ words (spins x) 2 := by
  have h₁ := join (marked_J x) (marked_B x)
  have h₂ := join (marked_B x) (marked_J x)
  have h := (words (spins x) (1+1)).add_mem h₁ h₂
  have hh := Submodule.smul_mem _ ((2:ℂ)⁻¹) h
  rwa [clifford,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at hh

end QGCT.Blocks
