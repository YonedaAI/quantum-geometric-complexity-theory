module

public import QGCT.Quantum.ResidualShortcut

/-!
# Six candidate savings at two labels with a shared reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

variable {r s t l : Fin C.size}

structure Joint (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (i j : Fin n) (g r s h u v : Fin C.size) (b : Bool) : Prop
    extends D.Rules P X Y where
  sealed : D.sealed P X Y
  left : i ∈ D.selected k X Y
  right : j ∈ D.selected k X Y
  ne : i ≠ j
  first : D.Twins i g r
  second : D.Twins j g s
  distinct : r ≠ s
  middle : D.Pair g b (.input i) (.input j)
  one : h ∈ D.exits g
  two : u ∈ D.exits r
  three : v ∈ D.exits s

namespace Joint

variable (J : D.Joint k P X Y i j g r s h u v b)

include J

lemma swap : D.Joint k P X Y j i g s r h v u b :=
  ⟨J.toRules,J.sealed,J.right,J.left,J.ne.symm,J.second,J.first,J.distinct.symm,
    J.middle.swap,J.one,J.three,J.two⟩

lemma hsafe : D.Safe Y 4 h := (safe_reader J.left J.first.first).step J.one
lemma usafe : D.Safe Y 4 u := (safe_reader J.left J.first.second).step J.two

lemma hshape : ∃ w, D.Pair h (!b) (.gate g) w :=
  J.toRules.successor J.left J.first J.middle J.one

lemma rshape : ∃ w, D.Pair r (!b) (.input i) w :=
  J.toRules.other J.left J.first J.middle

lemma ushape : ∃ w, D.Pair u b (.gate r) w := by
  obtain ⟨_,hh⟩ := J.rshape
  simpa using J.toRules.successor J.left J.first.swap hh J.two

lemma hu : h ≠ u := J.toRules.different J.left J.first J.one J.two
lemma hr : h ≠ r := ne_of_mem_of_not_mem J.one
  (J.toRules.separate J.left J.first.first J.first.second)
lemma ug : u ≠ g := ne_of_mem_of_not_mem J.two
  (J.toRules.separate J.left J.first.second J.first.first)

lemma us : u ≠ s := by
  obtain ⟨_,hu⟩ := J.ushape
  obtain ⟨_,hs⟩ := J.swap.rshape
  intro e
  rw [e] at hu
  have := hu.bit hs
  cases b <;> cases this

lemma rfixed : D.FixedAt P {i,j} (!b) 1 (.gate r) (!b) := by
  obtain ⟨_,hr⟩ := J.rshape
  exact hr.force J.toRules (D.raw P (!b) (mem_insert_self _ _))

lemma sfixed : D.FixedAt P {i,j} (!b) 1 (.gate s) (!b) := by
  rw [pair_comm]
  exact J.swap.rfixed

lemma gfixed : D.FixedAt P {i,j} (!b) 1 (.gate g) (!b) :=
  J.middle.constant J.toRules (D.raw P (!b) (mem_insert_self _ _))
    (D.raw P (!b) (mem_insert_of_mem (mem_singleton_self _)))

lemma hfixed : D.FixedAt P {i,j} (!b) 2 (.gate h) (!b) := by
  obtain ⟨_,hh⟩ := J.hshape
  exact hh.force J.toRules J.gfixed

lemma usaved : u ∈ D.paid P Y {i,j} (!b) :=
  J.toRules.earn J.usafe.clear J.two J.rfixed (by decide)

lemma claimed : {g,r,s,h,u} ⊆ D.paid P Y {i,j} (!b) :=
  insert_subset ((Saved.fixed J.gfixed (by decide)).mem (safe_reader J.left J.first.first).clear)
    (insert_subset ((Saved.fixed J.rfixed (by decide)).mem (safe_reader J.left J.first.second).clear)
    (insert_subset ((Saved.fixed J.sfixed (by decide)).mem (safe_reader J.right J.second.second).clear)
    (insert_subset ((Saved.fixed J.hfixed (by decide)).mem J.hsafe.clear)
      (singleton_subset_iff.mpr J.usaved))))

lemma leaves : ∃ t ∈ D.exits h, t ≠ r ∧ t ≠ s :=
  J.toRules.depart J.left J.right J.first J.second J.middle J.one

end Joint

end Frame

end QGCT.Quantum.Residual
