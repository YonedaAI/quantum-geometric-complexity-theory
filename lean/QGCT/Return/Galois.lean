module

public import QGCT.Return.Euler
public import QGCT.Routing.Transfer

/-!
# The conjugating matrix as the Frobenius of a second cyclic parameter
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

abbrev period := lap D z + lap D z

instance positive_period : NeZero (period D z) :=
  ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.succ_pos _) _)⟩

abbrev Parameter :=
  Gal(Extension k p (period D z) / k) →* GL (Sites D z) ℂ

def spectral :=
  {v : ℝ | ∃ ρ : Parameter k p D z,
    Respects D s z S (ρ (frob k p (period D z))) ∧
    signal (Fintype.card k) (ρ (frob k p (period D z)^lap D z)).val = v}

theorem spectral_eq :
    spectral k p D s z S = values D s z S (Fintype.card k) := by
  ext v
  constructor
  · rintro ⟨ρ,hu,hv⟩
    rw [map_pow,Units.val_pow_eq_pow_val] at hv
    refine ⟨_,hu,?_,hv⟩
    have he : frob k p (period D z) ^ period D z = 1 := by
      have hl := pow_orderOf_eq_one (frob k p (period D z))
      rwa [frob_order] at hl
    rw [← Units.val_pow_eq_pow_val,← map_pow,he,map_one]
    rfl
  rintro ⟨U,hu,hp,rfl⟩
  have ht : U ^ period D z = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hp
  refine ⟨parameter k p (period D z) U ht,?_,?_⟩
  · rwa [parameter_frob]
  rw [map_pow,parameter_frob,Units.val_pow_eq_pow_val]

theorem spectral_maximum :
    IsGreatest (spectral k p D s z S)
      ((Fintype.card k:ℝ) * ((Fintype.card (Sites D z):ℝ) -
       2*((if z ∈ reach S D {s} then 0 else lap D z : ℕ):ℝ))) := by
  rw [spectral_eq]
  exact peak _ _ _ _ _
end QGCT.Return
