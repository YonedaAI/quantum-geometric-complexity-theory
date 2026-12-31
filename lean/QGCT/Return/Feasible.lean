module

public import QGCT.Return.Comparison

/-!
# Local and cofinite Frobenius comparisons for an arbitrary switching network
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

variable (D : Network α X) (s z : X) (S : Set α)

theorem inhabited : ∃ ρ : Parameter k p D z, Allowed k p s S ρ := by
  obtain ⟨σ,hs,hp,_⟩ := realizes D s z S
  have ht : basisPerm ℂ σ ^ period D z = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hp
  refine ⟨parameter k p _ _ ht,?_⟩
  rwa [Allowed,generator,parameter_frob]

theorem feasible :
    (∃ ρ : Parameter k p D z, Allowed k p s S ρ ∧ Fixed k p ρ) ↔ z ∈ reach S D {s} := by
  constructor
  · rintro ⟨ρ,ha,hf⟩
    exact path_of_clock ha hf
  intro h
  obtain ⟨σ,hs,hp⟩ := opened h
  have ht : basisPerm ℂ σ ^ period D z = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,period,pow_add,hp,one_mul]
    rfl
  refine ⟨parameter k p _ _ ht,?_⟩
  rw [Allowed,Fixed,generator,parameter_frob]
  exact ⟨hs,hp⟩

def AtPlace (P : Place k) :=
  ∃ ρ : Parameter k p D z, Allowed k p s S ρ ∧
    report k p ρ P = report k p (benchmark k p D z) P

theorem local_test (P : Place k) :
    AtPlace k p D s z S P ↔ Blind (lap D z) P ∨ z ∈ reach S D {s} := by
  rw [←feasible k p D s z S]
  constructor
  · rintro ⟨ρ,ha,he⟩
    exact ((compare_at k p ha P).mp he).imp_right (fun h => ⟨_,ha,h⟩)
  rintro (hb|⟨ρ,ha,hf⟩)
  · obtain ⟨ρ,ha⟩ := inhabited k p D s z S
    exact ⟨ρ,ha,(compare_at k p ha P).mpr (.inl hb)⟩
  exact ⟨ρ,ha,(compare_at k p ha P).mpr (.inr hf)⟩

def Almost :=
  ∃ ρ : Parameter k p D z, Allowed k p s S ρ ∧
    ∀ᶠ P in Filter.cofinite, report k p ρ P = report k p (benchmark k p D z) P

theorem almost_iff : Almost k p D s z S ↔ z ∈ reach S D {s} := by
  rw [←feasible k p D s z S]
  exact exists_congr fun ρ => and_congr_right fun h => fixed_iff k p h

theorem pointwise :
    (∀ᶠ P in Filter.cofinite, AtPlace k p D s z S P) ↔ Almost k p D s z S := by
  rw [almost_iff]
  constructor
  · intro h
    have hf := Filter.eventually_cofinite.mp h
    obtain ⟨P,hP,hodd⟩ := large_odd k hf.toFinset
    have ha : AtPlace k p D s z S P :=
      by_contradiction fun h' => hP (hf.mem_toFinset.mpr h')
    exact ((local_test k p D s z S P).mp ha).resolve_left (detects_odd _ hodd)
  exact fun h => Filter.Eventually.of_forall fun P => (local_test k p D s z S P).mpr (.inr h)
end QGCT.Return
