module

public import QGCT.Masking.QueryVectorDoubleCount

/-!
# Sharp rank control of diagonal losses for induced Frobenius
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

theorem frob_fixed_row (f : W → Bool) (x : W) (z : Q → W)
    (hx : (probeFrob h s f).val (fun _ => x) z ≠ 0) : z = fun _ => x := by
  have he := of_not_not (fun he => hx (frob_sparse h s f _ _ he))
  funext i
  simpa using (congrFun he ((frob K p l) • i)).symm

theorem frob_fixed_col (f : W → Bool) (x : W) (z : Q → W)
    (hx : (probeFrob h s f).val z (fun _ => x) ≠ 0) : z = fun _ => x :=
  of_not_not (fun he => hx (frob_sparse h s f _ _ he))

/-- A rank-one error can destroy at most one constant-row match,
even when a permutation mixes the constant and nonconstant rows. -/
theorem fixed_losses (f g : W → Bool) (π : Equiv.Perm (Q → W)) :
    let D := (probeFrob h s f).val - (probeFrob h t g).val.submatrix π π
    #{x : W | D (fun _ => x) (fun _ => x) ≠ 0} ≤ D.rank := by
  let A := (probeFrob h s f).val
  let B := (probeFrob h t g).val
  let D := A - B.submatrix π π
  let a := fun (x : W) (_ : Q) => x
  let b := π.symm ∘ a
  have ha : Function.Injective a := fun _ _ he => congrFun he (QuotientGroup.mk 1)
  have hb : Function.Injective b := π.symm.injective.comp ha
  have hD (z j) (hz : D z j ≠ 0) : A z j ≠ 0 ∨ B (π z) (π j) ≠ 0 := by
    by_contra! he
    apply hz
    rw [show D = A - B.submatrix π π from rfl,Matrix.sub_apply,Matrix.submatrix_apply,
      he.1,he.2,sub_zero]
  have hπ (y) : π (b y) = a y := π.apply_symm_apply _
  have h₁ (x) : A (a x) (a x) ≠ 0 := (induced_diagonal_ne_zero_iff h s f _).mpr ⟨x,rfl⟩
  have h₂ (y) : B (a y) (a y) ≠ 0 := (induced_diagonal_ne_zero_iff h t g _).mpr ⟨y,rfl⟩
  apply diagonal_failures D a b ha hb _ _ (defect_sparse h s t f g π)
  · intro x y j hxy hj z hz
    have hy : π (a x) = a y := (congrArg π hxy).trans (hπ y)
    have hj' : j = a x := by
      rcases hD _ _ hj with hj|hj
      · exact frob_fixed_row h s f x j hj
      rw [hy] at hj
      exact π.injective ((frob_fixed_row h t g y _ hj).trans hy.symm)
    rw [hj'] at hz
    rcases hD _ _ hz with hz|hz
    · exact frob_fixed_col h s f x _ hz
    rw [hy] at hz
    exact π.injective ((frob_fixed_col h t g y _ hz).trans hy.symm)
  · intro x hx
    have he : A (a x) (a x) = B (π (a x)) (π (a x)) := sub_eq_zero.mp hx
    obtain ⟨y,hy⟩ := (induced_diagonal_ne_zero_iff h t g (π (a x))).mp
      (show B _ _ ≠ 0 by rw [← he];exact h₁ x)
    exact ⟨y,π.injective ((hπ y).trans hy.symm)⟩
  intro y hy
  have he : A (b y) (b y) = B (π (b y)) (π (b y)) := sub_eq_zero.mp hy
  rw [hπ] at he
  obtain ⟨x,hx⟩ := (induced_diagonal_ne_zero_iff h s f (b y)).mp
    (show A _ _ ≠ 0 by rw [he];exact h₂ y)
  exact ⟨x,hx.symm⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
