module

public import QGCT.Langlands.TensorInduction
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.BigOperators

/-!
# Tensor induction from a finite-index subgroup

Choose left-coset representatives for `G ⧸ H`. Every representation of
`H` gives a local transport cocycle and hence a representation of `G` on
the tensor power indexed by the cosets. We prove the entry formula, the
cycle-return character formula, and independence of the chosen section
up to a single conjugation. The subgroup need not be normal.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace QGCT.Langlands

variable {G X R : Type*} [Group G] {H : Subgroup G}

/-- A section of the left-coset quotient map. -/
structure CosetSection (H : Subgroup G) where
  rep : (G ⧸ H) → G
  projects : ∀ i, (rep i : G ⧸ H) = i

namespace CosetSection

/-- One section is always available by choosing representatives. -/
noncomputable def chosen (H : Subgroup G) : CosetSection H where
  rep := Quotient.out
  projects := QuotientGroup.out_eq'

variable (s : CosetSection H)

/-- Local transport from the input coset `g⁻¹ • i` to the output coset `i`
is an actual element of the subgroup. -/
def transition (g : G) (i : G ⧸ H) : H :=
  ⟨(s.rep i)⁻¹ * (g * s.rep (g⁻¹ • i)), QuotientGroup.eq.mp (by
    change (s.rep i : G ⧸ H) = g • (s.rep (g⁻¹ • i) : G ⧸ H)
    rw [s.projects, s.projects, smul_inv_smul])⟩

@[simp] theorem transition_val (g : G) (i : G ⧸ H) :
    (s.transition g i : G) = (s.rep i)⁻¹ * (g * s.rep (g⁻¹ • i)) := rfl

@[simp] theorem transition_one (i : G ⧸ H) : s.transition 1 i = 1 := by
  apply Subtype.ext
  simp

theorem transition_mul (g h : G) (i : G ⧸ H) :
    s.transition (g * h) i = s.transition g i * s.transition h (g⁻¹ • i) := by
  apply Subtype.ext
  simp [_root_.mul_inv_rev, mul_smul, _root_.mul_assoc]

/-- Changing representatives at a slot contributes an element of `H`. -/
def change (t : CosetSection H) (i : G ⧸ H) : H :=
  ⟨(t.rep i)⁻¹ * s.rep i, QuotientGroup.eq.mp ((t.projects i).trans (s.projects i).symm)⟩

theorem change_transition (t : CosetSection H) (g : G) (i : G ⧸ H) :
    s.change t i * s.transition g i = t.transition g i * s.change t (g⁻¹ • i) := by
  apply Subtype.ext
  simp [change, _root_.mul_assoc]

/-- Along a whole cycle the input and output coset agree. The subgroup
element is the corresponding conjugate of a power of `g`. -/
theorem transition_return (g : G) (q : Cycles (inputSlots (G ⧸ H) g)) :
    (s.transition (g ^ cycleLength q) q.out : G) =
      (s.rep q.out)⁻¹ * (g ^ cycleLength q * s.rep q.out) := by
  rw [transition_val, return_power_fixes]

variable [Fintype X] [DecidableEq X] [CommSemiring R] (ρ : H →* GL X R)

/-- Apply the subgroup representation to the transport cocycle. -/
def datum : TensorDatum G (G ⧸ H) X R where
  localMap g i := ρ (s.transition g i)
  one_map i := by rw [transition_one, map_one]
  mul_map g h i := by rw [transition_mul, map_mul]

variable [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]

/-- Tensor induction from a finite-index subgroup. -/
def induce : G →* GL ((G ⧸ H) → X) R := (s.datum ρ).tensorInduction

theorem induce_entry (g : G) (x y : (G ⧸ H) → X) :
    (s.induce ρ g).val x y = ∏ i, (ρ (s.transition g i)).val (x i) (y (g⁻¹ • i)) :=
  (s.datum ρ).tensorInduction_entry g x y

open scoped Classical in
/-- The character of tensor induction is the product of the subgroup
characters on the return elements. -/
theorem induce_character (g : G) :
    (s.induce ρ g).val.trace =
      ∏ q : Cycles (inputSlots (G ⧸ H) g),
        (ρ (s.transition (g ^ cycleLength q) q.out)).val.trace :=
  (s.datum ρ).tensorInduction_character g

omit [DecidableEq X] in
/-- The induced representation has the expected exponential dimension. -/
theorem basis_card :
    Fintype.card ((G ⧸ H) → X) = Fintype.card X ^ Fintype.card (G ⧸ H) :=
  Fintype.card_fun

/-- One tensor-product change of basis conjugates every group element. -/
theorem induce_conjugate (t : CosetSection H) (g : G) :
    let u := tensorGL (fun i => ρ (s.change t i))
    u.val * (s.induce ρ g).val * (u⁻¹).val = (t.induce ρ g).val := by
  have he := (s.datum ρ).tensorInduction_intertwines (t.datum ρ)
    (fun i => ρ (s.change t i)) (by
      intro a i
      exact congrArg Units.val (by
        change ρ (s.change t i) * ρ (s.transition a i) =
          ρ (t.transition a i) * ρ (s.change t (a⁻¹ • i))
        rw [← map_mul, ← map_mul, change_transition])) g
  dsimp only [induce]
  rw [he, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem induce_character_independent (t : CosetSection H) (g : G) :
    (s.induce ρ g).val.trace = (t.induce ρ g).val.trace := by
  rw [← s.induce_conjugate ρ t g, Matrix.trace_units_conj]

end CosetSection

end QGCT.Langlands
