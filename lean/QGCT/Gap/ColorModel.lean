module

public import QGCT.Gap.ColorUpper

/-!
# Boolean test paths for a graph represented by disjoint sets

Each vertex is represented by a nonempty set of support bits.
Two vertices conflict if and only if their sets are disjoint.
Also allocate one marker and two private bits per vertex, and a
single common control bit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} {G : V → V → Prop}

structure Model (G : V → V → Prop) (I : Type) where
  support : V → Set I
  inhabited : ∀ v, (support v).Nonempty
  conflict : ∀ u v, G u v ↔ Disjoint (support u) (support v)

abbrev Index (V I : Type) := Option (I ⊕ V ⊕ V ⊕ V)

variable [Fintype V] [Fintype I]

abbrev arity (V I : Type) [Fintype V] [Fintype I] := Fintype.card (Index V I)

theorem arity_eq : arity V I = Fintype.card I + 3*Fintype.card V + 1 := by
  simp only [arity,Index,Fintype.card_option,Fintype.card_sum]
  omega

namespace Model

variable (M : Model G I) {u v : V}

def idx := Fintype.equivFin (Index V I)

def atom (v : V) (a b : Bool) : Index V I → Bool
  | none => false
  | some (.inl i) => decide (i ∈ M.support v)
  | some (.inr (.inl w)) => decide (w = v)
  | some (.inr (.inr (.inl w))) => a && decide (w = v)
  | some (.inr (.inr (.inr w))) => b && decide (w = v)

def block (v : V) (a b : Bool) : BitString (arity V I) :=
  M.atom v a b ∘ idx.symm

@[simp] theorem block_idx (v : V) (a b : Bool) (i : Index V I) :
    M.block v a b (idx i) = M.atom v a b i := by simp [block]

theorem block_mono (v : V) {a b c d : Bool} (ha : a ≤ c) (hb : b ≤ d) :
    M.block v a b ≤ M.block v c d := by
  intro i
  obtain ⟨i,rfl⟩ := idx.surjective i
  rw [block_idx,block_idx]
  rcases i with _ | (_ | _ | w | w)
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · by_cases h : w = v <;> simp [atom,h,ha]
  by_cases h : w = v <;> simp [atom,h,hb]

theorem block_disjoint (h : G u v) :
    M.block u true true ≤ mirror (M.block v true true) := by
  have hne : u ≠ v := by
    rintro rfl
    obtain ⟨i,hi⟩ := M.inhabited u
    exact Set.disjoint_left.mp ((M.conflict _ _).mp h) hi hi
  intro k
  obtain ⟨i,rfl⟩ := idx.surjective k
  rw [Bool.le_iff_imp]
  simp only [mirror,block_idx]
  rcases i with _ | (j | w | w | w)
  · simp [atom]
  · simp [atom]
    exact fun hu => Set.disjoint_left.mp ((M.conflict _ _).mp h) hu
  all_goals simp [atom]; exact fun he => he.symm ▸ hne

theorem block_inter (h : M.block u false false ≤ mirror (M.block v false false)) : G u v := by
  apply (M.conflict _ _).mpr
  apply Set.disjoint_left.mpr
  intro i hu hv
  have hh := h (idx (some (.inl i)))
  simp [mirror,atom,hu,hv,Bool.le_iff_imp] at hh

theorem block_tag {a b c d : Bool} (h : M.block u a b ≤ M.block v c d) : u = v := by
  have hh := h (idx (some (.inr (.inl u))))
  simpa [atom,Bool.le_iff_imp] using hh

def path (v : V) : Fan.Path (arity V I) where
  a := fun _ => false
  b := M.block v false false
  c := M.block v true false
  d := M.block v true true
  ab _ := Bool.false_le _
  bc := M.block_mono _ (by decide) le_rfl
  cd := M.block_mono _ le_rfl (by decide)

def diagram : Diagram G (arity V I) :=
  ⟨M.path,fun _ _ h => M.block_disjoint h⟩

end Model

end QGCT.Gap.Slices.Colors
