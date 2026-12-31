module

public import QGCT.Catalog.SATWitnessSAT

/-!
# An obstruction for bounded-error existential SAT verification

With one finite machine the witness, space, and time budgets must
have a product growing at least quadratically up to a logarithm.
This includes all affine constants in the CSLib class definition.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Witness

open Parity

variable {r j a g q : ℕ}

open Coins

variable {P : MultiTapePTM k Bool Q} {w : List Bool} {v : ℝ}

open Asymptotics Filter

variable {l t s : ℕ → ℕ}

def weight (l t s : ℕ → ℕ) (m : ℕ) :=
  (m.size+4)*((l m+1)*((s m+1)*(t m+1)))

private theorem reorder (a b c e f g h : ℕ) :
    a*b*(e*f*(c*(e*g)*(e*h))) = a*c*e^3*(b*(f*(g*h))) := by ring

private theorem affine (a b u : ℕ) :
    a*u+b+5 ≤ (a+b+5)*(u+1) := by nlinarith

theorem required
    (H : (sat.language : Set (List Bool)) ∈ ExistsBPTISP encBits l t s) :
    ∃ C : ℕ, ∀ m : ℕ, 86016 ≤ m → m^2 ≤ C*weight l t s m := by
  obtain ⟨a,b,k,Q,hQ,P,h⟩ := mem_ExistsBPTISP_iff.mp H
  let K := Nat.size (3*(Nat.card Q+1)) + (3*k+2)
  let A := a+b+5
  refine ⟨34816*K*A^3,fun m hm => ?_⟩
  have hh : Checks P (fun n => a*l n+b) (fun n => a*t n+b) (fun n => a*s n+b) := h
  have hl : a*l m+b+5 ≤ A*(l m+1) := affine a b _
  have ht : a*t m+b ≤ A*(t m+1) :=
    (Nat.le_add_right _ 5).trans (affine a b _)
  have hs : a*s m+b+1 ≤ A*(s m+1) :=
    (Nat.add_le_add_left (by decide : 1 ≤ 5) _).trans (affine a b _)
  have hb : costBits k Q (a*t m+b) (a*s m+b) ≤ K*(A*(s m+1)) :=
    (Coins.width _ _ _ _).trans (Nat.mul_le_mul_left _ hs)
  exact (hh.required hm).trans ((Nat.mul_le_mul_left (34816*(m.size+4))
    (Nat.mul_le_mul hl (Nat.mul_le_mul hb ht))).trans_eq
      (reorder 34816 (m.size+4) K A (l m+1) (s m+1) (t m+1)))

theorem obstruction
    (h : ∀ C : ℕ, ∃ m : ℕ, 86016 ≤ m ∧ C*weight l t s m < m^2) :
    (sat.language : Set (List Bool)) ∉ ExistsBPTISP encBits l t s := by
  intro H
  obtain ⟨C,hC⟩ := required H
  obtain ⟨m,hm,he⟩ := h C
  exact he.not_ge (hC m hm)

theorem littleO (h : (fun m => (weight l t s m : ℝ)) =o[atTop] (fun m => (m:ℝ)^2)) :
    (sat.language : Set (List Bool)) ∉ ExistsBPTISP encBits l t s := by
  apply obstruction
  intro C
  have hc : 0 < (C:ℝ)+1 := by positivity
  obtain ⟨m,hm,ht⟩ := ((eventually_ge_atTop 86016).and
    (h.def (show (0:ℝ) < ((C:ℝ)+1)⁻¹ by positivity))).exists
  refine ⟨m,hm,?_⟩
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at ht
  have hp : 0 < (m:ℝ)^2 := by
    have hm' : 0 < m := by omega
    positivity
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg C)
  have hv : (C:ℝ) * (weight l t s m : ℝ) < (m:ℝ)^2 := by
    refine hu.trans_lt ?_
    rw [← mul_assoc,← div_eq_mul_inv]
    exact mul_lt_of_lt_one_left hp ((div_lt_one hc).mpr (by linarith))
  exact_mod_cast hv


end Witness

end QGCT.Catalog.Split
