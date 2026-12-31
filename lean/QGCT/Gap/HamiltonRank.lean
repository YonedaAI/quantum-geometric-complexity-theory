module

public import QGCT.Gap.HamiltonCoverage
public import QGCT.Gap.CutObstruction

/-!
# Linear rank, coverage tests and local gate obstructions

For every m ≥ 2 one finite family of tests gives all three
statements, simultaneously over every division ring. Every
test separates Hamiltonicity from the primary inputs while
passing all constant and negation operations.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Hamilton

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics

variable {m : ℕ} {U A : Finset (Fin m)} {u v w i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {x : BitString (m*m)} {z : BitString m}

open QGCT.Gap.Slices.Cut.Cover

def budget (m : ℕ) := 2^pivots m

theorem budget_pos (m : ℕ) : 0 < budget m := Nat.two_pow_pos _

theorem floor_pos (h : 2 ≤ m) : 0 < floorPrice m := by
  have hm : (2:ℝ) ≤ m := by exact_mod_cast h
  unfold floorPrice
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

theorem test_family (hm : 2 ≤ m) :
    ∃ (Ω : Type) (_ : Fintype Ω) (Q : Ω → Check (m*m)),
      Family (budget m) (directedHamiltonian m) Q ∧
      budget m * floorPrice m ≤ Fintype.card Ω := by
  obtain ⟨p,hp⟩ := coverage hm
  obtain ⟨Ω,hΩ,Q,hQ,he⟩ := Cover.trim p (directedHamiltonian m)
  refine ⟨Ω,hΩ,Q,hQ,?_⟩
  rw [he]
  have h : (budget m:ℝ) * twice m ≤ 2*p.value {directedHamiltonian m} := by
    unfold budget
    exact_mod_cast hp
  rw [twice_eq hm] at h
  linarith only [h]

theorem tests (hm : 2 ≤ m) :
    ∃ (Ω : Type) (_ : Fintype Ω) (A : Ω → Pool (m*m)),
      budget m * floorPrice m ≤ Fintype.card Ω ∧
      (∀ i, Separates (A i) (directedHamiltonian m)) ∧
      Coverage.Legal (unit Ω) A (budget m) ∧
      ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction (m*m)),
        #{j | Violation (A j) o v} ≤ budget m * Branch.binary o := by
  obtain ⟨Ω,hΩ,Q,hQ,he⟩ := test_family hm
  refine ⟨Ω,hΩ,fun j => Cover.pass (Q j),he,hQ.separates,hQ.legal,?_⟩
  intro o v
  simpa [Violation,Cover.pass] using hQ.loss o v

theorem rank (K : Type*) [DivisionRing K] (hm : 2 ≤ m) :
    ∃ (Ω : Type) (_ : Fintype Ω) (V : BooleanFunction (m*m) → Submodule K (Ω → K)),
      let d := fun S => Module.finrank K (LinearRank.Subspaces.total V S)
      budget m * floorPrice m ≤ Fintype.card Ω ∧
      d (inputs (m*m)) = 0 ∧ d {directedHamiltonian m} = Fintype.card Ω ∧
      ∀ (S : Pool (m*m)) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction (m*m)),
        (∀ i, v i ∈ S) → d (insert (applyGate o v) S) ≤ d S + budget m * Branch.binary o := by
  obtain ⟨Ω,hΩ,Q,hQ,he⟩ := test_family hm
  exact ⟨Ω,hΩ,subspaces K Q,he,hQ.rank K⟩

theorem adversary (hm : 2 ≤ m) {I : Type} [Fintype I] (o : I → Op)
    (v : ∀ j, Fin (signature.Arity (o j)) → BooleanFunction (m*m))
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ A, Separates A (directedHamiltonian m) ∧
      floorPrice m * violationWeight A o v w ≤ Cover.weight o w := by
  obtain ⟨Ω,hΩ,Q,hQ,he⟩ := test_family hm
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (budget_pos m)
  have hp := (mul_pos hb (floor_pos hm)).trans_le he
  have hne : Nonempty Ω := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hp)
  obtain ⟨A,hA,ha⟩ := hQ.adversary o v w hw
  refine ⟨A,hA,le_of_mul_le_mul_left ?_ hb⟩
  rw [← mul_assoc]
  have hz : 0 ≤ violationWeight A o v w := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (Coverage.ind_nonneg _)
  exact (mul_le_mul_of_nonneg_right he hz).trans ha

end QGCT.Gap.Slices.Cut.Hamilton
