module

public import QGCT.Transport.Subspaces
public import QGCT.Transport.Relations

/-!
# The signed slot action as a rotation and a scalar on each label
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix Cslib
open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

variable {n j d : ℕ}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H
local notation "V" => (Q → BitString n)
local notation "Index" => CosetSection H × BooleanFunction j × Gal(Extension K p l / K)
variable {F G : BitString n → BitString j}
set_option synthInstance.maxSize 1024

def turn {A T Z : Type*} [Group A] [MulAction A T] (γ : A) (x : T → Z) :=
  fun i => x (γ • i)

def weight (s : CosetSection H) (π : BooleanFunction j) (γ : Gal(Extension K p l / K))
    (b : Q → BitString j) : ℂ :=
  ∏ i : Q, if active h (s.transition γ i) then phaseSign (π (b i)) else 1

omit [Fintype Q] [DecidableEq Q] in
theorem sign_entry (π : BooleanFunction j) (a : H) (x : BitString n) :
    (probeParameter h (π ∘ F) a).val x x =
       if active h a then phaseSign (π (F x)) else 1 := by
  rw [probeParameter_active]
  split <;> simp [Phase.matrix,phaseSign]

theorem rotated_action (s : CosetSection H) (π : BooleanFunction j)
    (γ : Gal(Extension K p l / K)) (v : V → ℂ) (y : V) :
    (operators h F (s,π,γ) *ᵥ v) y =
      weight h s π γ (labels F y) * v (turn γ y) := by
  change (∑ x : V, (s.induce (probeParameter h (π ∘ F)) γ).val y x * v x) = _
  rw [Finset.sum_eq_single (turn γ y)]
  · rw [CosetSection.induce_entry, weight]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    simp only [turn,smul_inv_smul,labels,Function.comp_apply]
    exact sign_entry h π _ _
  · intro x _ hx
    rw [CosetSection.induce_entry]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have e : y (γ • i) ≠ x (γ⁻¹ • γ • i) := by
      simpa [turn] using Ne.symm hi
    apply mul_eq_zero.mpr
    left
    apply Finset.prod_eq_zero (mem_univ (γ • i))
    exact probeParameter_offDiagonal h (π ∘ F) _ e
  · simp

theorem rotated_plain (s : CosetSection H) (γ : Gal(Extension K p l / K))
    (v : V → ℂ) :
    (s.induce (probeParameter h (fun _ => false : BooleanFunction n)) γ).val *ᵥ v =
      v ∘ turn γ := by
  funext y
  simpa [operators, weight,phaseSign] using
    (rotated_action h (F:=id) s (fun _ => false) γ v y)
end QGCT.Transport
