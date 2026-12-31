module

public import QGCT.Masking.QuerySparseCoords

/-!
# Phase probes closed under independent disjunction

A probe records its failure contraction. Tensoring those contractions
multiplies the failure probabilities. The complementary effect can be
used before support compression, with the summed query budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open Noise (combine emptyTable)
open scoped Classical

namespace Coherent.Sparsify

open Cycles (row energy observed)
open Fingerprint
open Coherent.Dense (mask mask_char mask_size Tuples)
open Coherent.Dense.Quadratic (Sparse)

variable {n m l c k t s q D B r : ℕ} {f g u : BooleanFunction n}
    {z : Fin m → BitString n} {δ ε : ℝ}
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

structure Probe (n : ℕ) where
  k : ℕ
  I : Type
  J : Type
  [finite : Fintype I]
  [out : Fintype J]
  [has : Nonempty I]
  Z : I → Tuples n k
  T : Coord I →ₗ[ℂ] Coord J
  bounded : ∀ x, ‖T x‖^2 ≤ ‖x‖^2

attribute [instance] Probe.finite Probe.out Probe.has

namespace Probe

def score (P : Probe n) (f : BooleanFunction n) := 1 - ‖P.T (phase P.Z f)‖^2

theorem valid (P : Probe n) (f : BooleanFunction n) : 0 ≤ P.score f ∧ P.score f ≤ 1 :=
  ⟨sub_nonneg.mpr ((P.bounded _).trans_eq (phase_unit P.Z f)),sub_le_self _ (sq_nonneg _)⟩

theorem realize (P : Probe n) :
    ∃ A : Module.End ℂ (Space n (Bool × P.I)), A.IsSymmetric ∧ IsEffect A ∧
      ∀ f, prob A (state (fun i => mask (P.Z i)) f) = P.score f := by
  let T := P.T ∘ₗ readout n P.I
  have he (z) : prob (LinearMap.adjoint T ∘ₗ T) z = ‖T z‖^2 := by
    rw [prob,LinearMap.comp_apply,LinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have ha : IsEffect (LinearMap.adjoint T ∘ₗ T) := by
    intro z
    rw [he]
    exact ⟨sq_nonneg _,(P.bounded _).trans (readout_norm z)⟩
  refine ⟨1 - LinearMap.adjoint T ∘ₗ T,LinearMap.IsSymmetric.one.sub
    (LinearMap.isSymmetric_adjoint_comp_self T),ha.compl,fun f => ?_⟩
  rw [prob_compl,he,(reaches (fun i => mask (P.Z i)) (fun i => mask_size _)).norm,one_pow]
  simp only [T,LinearMap.comp_apply,readout_state,score]

def shifted (P : Probe n) (x : BitString n) : Probe n :=
  {P with Z := fun i j => shift x (P.Z i j)}

theorem shifted_score (P : Probe n) (x : BitString n) (f : BooleanFunction n) :
    (P.shifted x).score f = P.score (translates f x) := by
  have hh : phase (fun i j => shift x (P.Z i j)) f = phase P.Z (translates f x) := by
    apply PiLp.ext
    intro i
    simp only [phase,mask_char,translates]
  exact congrArg (fun w => 1 - ‖P.T w‖^2) hh

def either (P Q : Probe n) : Probe n where
  k := P.k + Q.k
  I := P.I × Q.I
  J := P.J × Q.J
  Z ij := Fin.append (P.Z ij.1) (Q.Z ij.2)
  T := tensor P.T Q.T
  bounded := tensor_bound P.bounded Q.bounded

theorem either_score (P Q : Probe n) (f : BooleanFunction n) :
    (P.either Q).score f = 1 - (1-P.score f)*(1-Q.score f) := by
  change 1 - ‖tensor P.T Q.T
    (phase (fun ij : P.I × Q.I => Fin.append (P.Z ij.1) (Q.Z ij.2)) f)‖^2 = _
  rw [phase_product P.Z Q.Z,tensor_outer,outer_norm]
  simp only [score,sub_sub_cancel]

theorem either_bounds (P Q : Probe n) (f : BooleanFunction n) :
    P.score f ≤ (P.either Q).score f ∧ Q.score f ≤ (P.either Q).score f ∧
      (P.either Q).score f ≤ P.score f + Q.score f := by
  rw [either_score]
  obtain ⟨hp,hu⟩ := P.valid f
  obtain ⟨hq,hv⟩ := Q.valid f
  refine ⟨?_,?_,?_⟩ <;> nlinarith

def empty (n : ℕ) : Probe n where
  k := 0
  I := Unit
  J := Unit
  Z _ := Fin.elim0
  T := LinearMap.id
  bounded _ := le_rfl

theorem empty_score (f : BooleanFunction n) : (empty n).score f = 0 := by
  change 1 - ‖phase (empty n).Z f‖^2 = 0
  rw [phase_unit,sub_self]

theorem many (A : Fin r → Probe n) :
    ∃ P : Probe n, P.k = ∑ i, (A i).k ∧ (∀ i f, (A i).score f ≤ P.score f) ∧
      ∀ f, P.score f ≤ ∑ i, (A i).score f := by
  induction r with
  | zero =>
    exact ⟨empty n,by simp [empty],fun i => Fin.elim0 i,fun f => by simp [empty_score]⟩
  | succ r ih =>
    obtain ⟨Q,hk,h₁,h₂⟩ := ih (fun i => A i.succ)
    refine ⟨(A 0).either Q,by simp only [either,Fin.sum_univ_succ,hk],?_,fun f => ?_⟩
    · intro i f
      cases i using Fin.cases with
      | zero => exact (either_bounds ..).1
      | succ j => exact (h₁ j f).trans (either_bounds ..).2.1
    rw [Fin.sum_univ_succ]
    exact (either_bounds ..).2.2.trans (add_le_add le_rfl (h₂ f))

end Probe

end Coherent.Sparsify

end QGCT.Masking
