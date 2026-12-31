module

public import QGCT.Torsion.Domains
public import Mathlib.GroupTheory.CoprodI

/-!
# Canonical presentation map from the cyclic free product
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

open Monoid

def period (b : Bool) := if b then 2 else 6

instance (b : Bool) : NeZero (period b) := ⟨by cases b <;> decide⟩

abbrev Factor (b : Bool) := Multiplicative (ZMod (period b))
abbrev Product := CoprodI Factor

variable {t : ℝ} (h : |t| < 1)

def gen (b : Bool) : GL₂ := if b then R h else U

theorem gen_period (b : Bool) : gen h b ^ period b = 1 := by
  cases b
  · exact U_six
  exact R_two h

theorem reduced (b : Bool) (k : ℕ) :
    gen h b ^ (k % period b) = gen h b ^ k := by
  calc
    _ = gen h b ^ (k % period b + period b * (k / period b)) := by
      rw [pow_add,pow_mul,gen_period,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

def cyclic (b : Bool) : Factor b →* GL₂ where
  toFun i := gen h b ^ i.toAdd.val
  map_one' := by change gen h b ^ (0 : ZMod (period b)).val = _; rw [ZMod.val_zero,pow_zero]
  map_mul' i j := by
    change gen h b ^ (i.toAdd + j.toAdd).val = _
    rw [ZMod.val_add,reduced,pow_add]

def presentation : Product →* GL₂ := CoprodI.lift (cyclic h)

theorem has_generator (i : Bool) : gen h i ∈ (presentation h).range := by
  let m : Factor i := Multiplicative.ofAdd 1
  refine ⟨CoprodI.of (M := Factor) m,?_⟩
  rw [presentation,CoprodI.lift_of]
  change gen h i ^ (1 : ZMod (period i)).val = _
  rw [ZMod.val_one'' (by cases i <;> decide),pow_one]

theorem gen_mem (i : Bool) : gen h i ∈ group U (R h) := by
  apply Subgroup.subset_closure
  cases i <;> simp [gen]

theorem presentation_range : (presentation h).range = group U (R h) := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    induction w using CoprodI.induction_on with
    | one => rw [map_one]; exact Subgroup.one_mem _
    | of i m =>
      rw [presentation,CoprodI.lift_of]
      exact Subgroup.pow_mem _ (gen_mem h i) m.toAdd.val
    | mul x y hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
  apply (Subgroup.closure_le _).mpr
  rintro x (rfl|hx)
  · exact has_generator h false
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact has_generator h true

theorem index_bounds (i : Bool) (m : Factor i) (hne : m ≠ 1) :
    0 < m.toAdd.val ∧ m.toAdd.val < period i := by
  refine ⟨Nat.pos_of_ne_zero (fun he => hne ?_),m.toAdd.val_lt⟩
  apply Multiplicative.toAdd.injective
  exact (ZMod.val_injective _ (he.trans ZMod.val_zero.symm))

end QGCT.Torsion
