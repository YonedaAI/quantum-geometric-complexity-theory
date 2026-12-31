module

public import QGCT.Return.Reference

/-!
# A clock comparison using actual local Frobenius elements
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity
open FiniteField QGCT.Langlands.Arithmetic QGCT.Cycles QGCT.Cycles.Switching
variable {X α : Type*} [Fintype X] [DecidableEq X]
    (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

open PowerSeries
variable {D : Network α X} {s z : X} {S : Set α}

def generator (ρ : Parameter k p D z) := ρ (frob k p (period D z))

def Allowed (s : X) (S : Set α) (ρ : Parameter k p D z) :=
  Respects D s z S (generator k p ρ)

def report (ρ : Parameter k p D z) (P : Place k) : PowerSeries ℂ :=
  inverseFactor (ρ (localFrob k p (period D z) P)).val (degree P)

theorem report_eq (ρ : Parameter k p D z) :
    report k p ρ = denominator (generator k p ρ) := by
  ext P : 1
  rw [report,denominator,generator,localFrob,map_pow]

def benchmark (D : Network α X) (z : X) : Parameter k p D z :=
  parameter k p (period D z) (reference D z) (reference_period D z)

theorem benchmark_eq (D : Network α X) (z : X) :
    report k p (benchmark k p D z) = denominator (reference D z) := by
  rw [report_eq,generator,benchmark,parameter_frob]

theorem finite_order (ρ : Parameter k p D z) : generator k p ρ ^ period D z = 1 := by
  have he := pow_orderOf_eq_one (frob k p (period D z))
  rw [frob_order] at he
  rw [generator,←map_pow,he,map_one]

def Fixed (ρ : Parameter k p D z) := (generator k p ρ).val ^ lap D z = 1

theorem fixed_iff {ρ : Parameter k p D z} (ha : Allowed k p s S ρ) :
    (∀ᶠ P in Filter.cofinite, report k p ρ P = report k p (benchmark k p D z) P) ↔
      Fixed k p ρ := by
  rw [benchmark_eq,report_eq,cofinite_iff k (governs ha)
    (reference_graded D z) (finite_order k p ρ) (reference_period D z),accepts_clock ha (finite_order k p ρ)]
  rfl

theorem compare_at {ρ : Parameter k p D z} (ha : Allowed k p s S ρ) (P : Place k) :
    report k p ρ P = report k p (benchmark k p D z) P ↔ Blind (lap D z) P ∨ Fixed k p ρ := by
  rw [report_eq,benchmark_eq,place_iff (governs ha) (reference_graded D z) (finite_order k p ρ)
      (reference_period D z),←rigid (governs ha) (reference_graded D z) (finite_order k p ρ)
      (reference_period D z),accepts_clock ha (finite_order k p ρ)]
  rfl
end QGCT.Return
