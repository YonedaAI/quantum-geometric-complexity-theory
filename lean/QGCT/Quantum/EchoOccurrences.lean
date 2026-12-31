module

public import QGCT.Quantum.EchoBall
public import QGCT.Quantum.ScopeSlots
public import QGCT.Quantum.TokenMatrix

/-!
# A bounded-degree presentation of circuit records
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

/-- One site per wire and one per use, including repeated argument slots. -/
abbrev Site (C : Circuit signature n 1) := Wire n C.size ⊕ C.Slot

def source (C : Circuit signature n 1) : Site C → Wire n C.size :=
  Sum.elim id C.slotWire

def raw (C : Circuit signature n 1) (i : Fin n) : Site C := .inl (.input i)

lemma raw_inj (C : Circuit signature n 1) : Function.Injective (raw C) :=
  fun _ _ e => Wire.input.inj (Sum.inl.inj e)

def copies (C : Circuit signature n 1) (w : Wire n C.size) :=
  univ.filter fun v : Site C => source C v = w

@[simp] lemma copies_iff {v : Site C} : v ∈ copies C w ↔ source C v = w := by simp [copies]

def rotate (C : Circuit signature n 1) (w : Wire n C.size) : Perm (Site C) :=
  (copies C w).exists_cycleOn.choose

lemma cyclic (C : Circuit signature n 1) (w : Wire n C.size) :
    (rotate C w).IsCycleOn ↑(copies C w) :=
  (copies C w).exists_cycleOn.choose_spec.1

def ahead (C : Circuit signature n 1) (v : Site C) := rotate C (source C v) v
def behind (C : Circuit signature n 1) (v : Site C) := (rotate C (source C v)).symm v

@[simp] lemma ahead_same (v : Site C) : source C (ahead C v) = source C v :=
  copies_iff.mp ((cyclic C _).apply_mem_iff.mpr (copies_iff.mpr rfl))

@[simp] lemma behind_same (v : Site C) : source C (behind C v) = source C v := by
  apply copies_iff.mp
  apply (cyclic C _).apply_mem_iff.mp
  simp [behind]

@[simp] lemma behind_ahead (v : Site C) : behind C (ahead C v) = v := by
  rw [behind,ahead_same,ahead,symm_apply_apply]

@[simp] lemma ahead_behind (v : Site C) : ahead C (behind C v) = v := by
  rw [ahead,behind_same,behind,apply_symm_apply]

def ports (C : Circuit signature n 1) (g : Fin C.size) : Finset (Site C) :=
  insert (.inl (.gate g)) (univ.image fun j => .inr ⟨g,j⟩)

def stage (C : Circuit signature n 1) : Site C → Option (Fin C.size)
  | .inl (.input _) => none
  | .inl (.gate g) => some g
  | .inr u => some u.1

@[simp] lemma ports_iff {v : Site C} : v ∈ ports C g ↔ stage C v = some g := by
  rcases v with (_|_)|⟨q,j⟩ <;> simp [ports,stage]
  constructor
  · rintro ⟨he,k,h⟩
    exact he.symm
  intro he
  subst q
  exact ⟨rfl,j,HEq.rfl⟩

lemma ports_card (C : Circuit signature n 1) (g : Fin C.size) :
    (ports C g).card ≤ 3 := by
  apply le_trans (card_insert_le _ _)
  have h : Fintype.card (Fin (signature.Arity (C.program.lines g).op)) ≤ 2 := by
    rw [Fintype.card_fin]
    exact Scope.arity C g
  exact Nat.add_le_add_right (card_image_le.trans ((card_univ.le).trans h)) _

end QGCT.Quantum.Echo
