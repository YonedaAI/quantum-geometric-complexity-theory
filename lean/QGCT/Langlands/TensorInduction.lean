module

public import QGCT.Langlands.CycleCharacter
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Tensor induction over an arbitrary finite group action

For a group `G` acting on a finite set `I`, a family of invertible matrices
`c g i` with the action cocycle law gives a representation on the tensor
product with basis `I → X`. Its character factors over the cycles of `g⁻¹`.
The matrix for an entire cycle is exactly the local matrix of the return
power of `g`. A one-dimensional twist can be included independently.

Only the slot set and local basis are assumed finite. The acting group need
not be finite and the action need not be transitive.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace QGCT.Langlands

variable {G I X R : Type*} [Group G]

/-- The input slot corresponding to output slot `i` is `g⁻¹ • i`. -/
def inputSlots (I : Type*) [MulAction G I] (g : G) : Equiv.Perm I :=
  MulAction.toPermHom G I g⁻¹

variable [MulAction G I]

@[simp] theorem inputSlots_apply (g : G) (i : I) : inputSlots I g i = g⁻¹ • i := rfl

@[simp] theorem inputSlots_one : inputSlots I (1 : G) = 1 := by
  rw [inputSlots, inv_one, map_one]

theorem inputSlots_mul (g h : G) :
    inputSlots I (g * h) = inputSlots I h * inputSlots I g := by
  rw [inputSlots, _root_.mul_inv_rev, map_mul]
  rfl

theorem inputSlots_pow (g : G) (n : ℕ) :
    inputSlots I (g ^ n) = inputSlots I g ^ n := by
  rw [inputSlots, ← inv_pow, map_pow]
  rfl

theorem return_power_fixes (g : G) (q : Cycles (inputSlots I g)) :
    (g ^ cycleLength q)⁻¹ • q.out = q.out := by
  rw [← inputSlots_apply, inputSlots_pow, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

/-- Local transport over the action. For a product `g * h`, the second
matrix acts at the input slot of the first. -/
structure TensorDatum (G I X R : Type*) [Group G] [MulAction G I] [Fintype X]
    [DecidableEq X] [Semiring R] where
  localMap : G → I → GL X R
  one_map : ∀ i, localMap 1 i = 1
  mul_map : ∀ g h i, localMap (g * h) i = localMap g i * localMap h (g⁻¹ • i)

variable [Fintype X] [DecidableEq X] [CommSemiring R]

/-- Tensoring any matrix representation with a scalar character. -/
def characterTwist (χ : G →* Rˣ) (ρ : G →* GL X R) : G →* GL X R :=
  MonoidHom.toHomUnits (G := G) (M := Matrix X X R)
    { toFun := fun g => (χ g).val • (ρ g).val
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, mul_smul]
        exact smul_comm _ _ _ }

@[simp] theorem trace_characterTwist (χ : G →* Rˣ) (ρ : G →* GL X R) (g : G) :
    (characterTwist χ ρ g).val.trace = (χ g).val * (ρ g).val.trace :=
  Matrix.trace_smul (χ g).val _

namespace TensorDatum

variable (c : TensorDatum G I X R)

/-- The cocycle law turns an ordered product along a path into transport
for a power of the acting element. -/
theorem path_product (g : G) (n : ℕ) (i : I) :
    (List.ofFn fun t : Fin n => (c.localMap g ((inputSlots I g)^[t.val] i)).val).prod =
      (c.localMap (g ^ n) i).val := by
  induction n generalizing i with
  | zero => simp [c.one_map]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ', c.mul_map, Units.val_mul]
    simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
      Function.iterate_succ_apply]
    rw [ih, inputSlots_apply]

theorem cycleProduct_eq_return (g : G) (q : Cycles (inputSlots I g)) :
    cycleProduct (fun i => (c.localMap g i).val) q =
      (c.localMap (g ^ cycleLength q) q.out).val :=
  c.path_product g (cycleLength q) q.out

variable [Fintype I] [DecidableEq I]

/-- The induced representation lives in dimension `card X ^ card I`. -/
def tensorInduction : G →* GL (I → X) R :=
  MonoidHom.toHomUnits (G := G) (M := Matrix (I → X) (I → X) R)
    { toFun := fun g => twistedTensor (inputSlots I g) fun i => (c.localMap g i).val
      map_one' := by simp [c.one_map]
      map_mul' := fun g h => by
        simp only [twistedTensor_mul, inputSlots_mul, c.mul_map, Units.val_mul, inputSlots_apply] }

@[simp] theorem tensorInduction_val (g : G) :
    (c.tensorInduction g).val = twistedTensor (inputSlots I g) fun i => (c.localMap g i).val :=
  rfl

theorem tensorInduction_entry (g : G) (x y : I → X) :
    (c.tensorInduction g).val x y =
      ∏ i, (c.localMap g i).val (x i) (y (g⁻¹ • i)) := rfl

/-- Compatible changes of basis on the local spaces give a single global
intertwiner, independent of the group element. -/
theorem tensorInduction_intertwines (d : TensorDatum G I X R) (u : I → GL X R)
    (h : ∀ g i, (u i).val * (c.localMap g i).val =
      (d.localMap g i).val * (u (g⁻¹ • i)).val) (g : G) :
    (tensorGL u).val * (c.tensorInduction g).val =
      (d.tensorInduction g).val * (tensorGL u).val :=
  tensorGL_intertwines (inputSlots I g) u _ _ (h g)

open scoped Classical in
/-- The complete finite action character formula. -/
theorem tensorInduction_character (g : G) :
    (c.tensorInduction g).val.trace =
      ∏ q : Cycles (inputSlots I g), (c.localMap (g ^ cycleLength q) q.out).val.trace := by
  rw [tensorInduction_val, trace_twistedTensor_cycles]
  exact Finset.prod_congr rfl fun q _ => congrArg Matrix.trace (c.cycleProduct_eq_return g q)

open scoped Classical in
/-- Scalar twists include sign characters and multiply the result once,
independently of the number of cycles. -/
theorem twisted_tensorInduction_character (χ : G →* Rˣ) (g : G) :
    (characterTwist χ c.tensorInduction g).val.trace =
      (χ g).val * ∏ q : Cycles (inputSlots I g),
        (c.localMap (g ^ cycleLength q) q.out).val.trace := by
  rw [trace_characterTwist, tensorInduction_character]

end TensorDatum

end QGCT.Langlands
