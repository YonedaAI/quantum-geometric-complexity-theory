module

public import QGCT.Quantum.ScatterTests

/-!
# A linear-size obstruction to combining the projection and all-cut methods

This single monotone predicate passes the projection, protected-row
and set-intersection tests for every split at once. Its general shared
circuit size is at most 1358 times the matrix length.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

open QGCT.Quantum.Panel QGCT.Quantum.Scope

variable {f : BooleanFunction (m*m)} {x y : BitString (m*m)}

namespace Blocks

variable (B : Blocks m)

theorem false_positive (hm : 22 ≤ m) :
    ∃ x, B.predicate x = true ∧ directedHamiltonian m x = false := by
  obtain ⟨x,hx,hn⟩ := Panel.false_positive hm
  exact ⟨x,Bool.or_eq_true_iff.mpr (Or.inl hx),hn⟩

lemma low_scan (h : ∀ v, (neighbors false v x).card < m-11) : B.scan x = false := by
  apply B.low
  intro a b ha _
  rw [high ((by decide : 11 ≤ 20).trans B.room)] at ha
  have := h a
  omega

theorem false_negative (hm : 13 ≤ m) :
    ∃ x, B.predicate x = false ∧ directedHamiltonian m x = true := by
  obtain ⟨x,⟨hf,hr⟩,hh⟩ := sparse_cycle hm
  exact ⟨x,by simp [predicate,accept,bounded_degree hf,bounded_degree hr,
    B.low_scan hf,B.low_scan hr],hh⟩

theorem tests (hm : 22 ≤ m) : Scatter.Tests B.predicate :=
  tests_of hm B.projections B.all_cuts

end Blocks

theorem barrier (hm : 65536 ≤ m) :
    ∃ (f : BooleanFunction (m*m)) (C : Circuit signature (m*m) 1),
      Scatter.Tests f ∧ Projections f ∧ AllCuts f ∧
      C.Computes interpretation (single f) ∧ C.size ≤ 1358*(m*m) ∧
      (∃ x, f x = true ∧ directedHamiltonian m x = false) ∧
      (∃ x, f x = false ∧ directedHamiltonian m x = true) := by
  obtain ⟨B⟩ := blocks (m:=m) (by omega)
  obtain ⟨C,hc,hs⟩ := B.circuit hm
  exact ⟨B.predicate,C,B.tests (by omega),B.projections,B.all_cuts,hc,hs,
    B.false_positive (by omega),B.false_negative (by omega)⟩

/-- A bound proved from the common hypotheses alone must be linear in
the matrix length. This does not bound the complexity of Hamiltonicity. -/
theorem ceiling (hm : 65536 ≤ m) (b : ℕ)
    (h : ∀ f : BooleanFunction (m*m), Scatter.Tests f → b ≤ complexity interpretation (single f)) :
    b ≤ 1358*(m*m) := by
  obtain ⟨f,C,ht,_,_,hc,hs,_⟩ := barrier hm
  exact (h f ht).trans ((complexity_le_of_computes C hc).trans hs)

end QGCT.Quantum.Scatter
