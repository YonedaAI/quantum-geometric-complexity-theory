module

public import QGCT.Cycles.Bridge

/-!
# A fixed pair of labeled maps for a network with a twisted boundary
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

abbrev Row (D : Network α X) := Fin (D.length+1) × X

/-- Each track advances to the next layer. Crossing the final layer
applies a single fixed permutation of the tracks. -/
def cylinder (D : Network α X) (π : Equiv.Perm X) : Equiv.Perm (Row D) :=
  let e : Equiv.Perm (Row D) := {
    toFun x := (x.1,if x.1=0 then π x.2 else x.2)
    invFun x := (x.1,if x.1=0 then π.symm x.2 else x.2)
    left_inv x := by rcases x with ⟨i,x⟩;by_cases h : i=0 <;> simp [h]
    right_inv x := by rcases x with ⟨i,x⟩;by_cases h : i=0 <;> simp [h] }
  ((finRotate (D.length+1)).prodCongr (Equiv.refl X)).trans e

theorem cylinder_apply (D : Network α X) (π : Equiv.Perm X) (i : Fin (D.length+1)) (x : X) :
    cylinder D π (i,x) = (finRotate _ i, if finRotate _ i=0 then π x else x) := rfl

theorem cylinder_step (D : Network α X) (π : Equiv.Perm X) (k : ℕ) (hk : k<D.length) (x : X) :
    cylinder D π (⟨k,by omega⟩,x) = (⟨k+1,by omega⟩,x) := by
  rw [cylinder_apply,finRotate_of_lt hk]
  simp [Fin.ext_iff]

theorem cylinder_last (D : Network α X) (π : Equiv.Perm X) (x : X) :
    cylinder D π (Fin.last D.length,x) = (0,π x) := by rw [cylinder_apply,finRotate_last];simp

theorem cylinder_trivial (D : Network α X) (i : Fin (D.length+1)) (x : X) :
    cylinder D 1 (i,x) = (finRotate _ i,x) := by simp [cylinder_apply]

def labels (D : Network α X) (π : Equiv.Perm X) : BinaryPool α (Row D) (Fin (D.length+1) × X) where
  F x := (x.1,(layer D x.1.val).key x.2)
  G x := ((cylinder D π x).1,(layer D (cylinder D π x).1.val).key (cylinder D π x).2)
  left a x := (layer D x.1.val).bit a x.2
  right a x := (layer D (cylinder D π x).1.val).bit a (cylinder D π x).2

theorem target_eq (D : Network α X) (π : Equiv.Perm X) (S : Set α) (x : Row D) :
    (labels D π).target S x = (labels D π).source S (cylinder D π x) := rfl

theorem source_tag (D : Network α X) (π : Equiv.Perm X) (S : Set α)
    (i : Fin (D.length+1)) (x : X) :
    (labels D π).source S (i,x) =
      ((i,((layer D i.val).tag S x).1),((layer D i.val).tag S x).2) := rfl

/-- Reindex each layer by its current routing permutation. -/
def coordinate (D : Network α X) (z : ℕ → Equiv.Perm X) : Equiv.Perm (Row D) where
  toFun x := (x.1,z x.1.val x.2)
  invFun x := (x.1,(z x.1.val).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem coordinate_apply (D : Network α X) (z : ℕ → Equiv.Perm X)
    (i : Fin (D.length+1)) (x : X) :
    coordinate D z (i,x)=(i,z i.val x) := rfl


end Switching

end QGCT.Cycles
