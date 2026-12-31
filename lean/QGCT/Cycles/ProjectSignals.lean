module

public import QGCT.Cycles.Project

/-!
# Zero extension of linear transfer through projected stages
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

variable {U : X → Prop} {g : Stage α X} {D : Network α X}

variable {K : Type*} [Field K]

def pad (U : X → Prop) (u : Subtype U → Y → K) : X → Y → K :=
  fun x => if hx : U x then u ⟨x,hx⟩ else 0

@[simp] theorem pad_val (u : Subtype U → Y → K) (x : Subtype U) :
    pad U u x.val=u x := by simp [pad,x.property]

variable [Fintype X] {u v : Subtype U → Y → K}

theorem Mix.pad (h : Mix S (project U g) u v) :
    Mix S g (Switching.pad U u) (Switching.pad U v) := by
  intro x
  by_cases hx : U x
  · obtain ⟨a,ha,he⟩ := h ⟨x,hx⟩
    let c : X → K := fun y => if hy : U y then a ⟨y,hy⟩ else 0
    refine ⟨c,?_,fun i => ?_⟩
    · intro z hz
      by_cases h' : U z
      · exact (project_tag _ _).mp (ha ⟨z,h'⟩ (by simpa [c,h'] using hz))
      exact (hz (by simp [c,h'])).elim
    have hsum : ∑ z, c z * Switching.pad U u z i =
        ∑ z : Subtype U, c z.val * Switching.pad U u z.val i := by
      rw [← sum_subtype (univ.filter U) (by simp) (fun z => c z * Switching.pad U u z i)]
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      have hn : ¬U y := fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [c,hn]
    rw [hsum]
    simp only [Switching.pad,dite_eq_left hx,he]
    apply sum_congr rfl
    intro z _
    simp [c,z.property]
  refine ⟨fun _ => 0,fun _ h => (h rfl).elim,fun i => ?_⟩
  simp [Switching.pad,hx]

theorem Evolves.pad (h : Evolves S (D.map (project U)) u v) :
    Evolves S D (Switching.pad U u) (Switching.pad U v) := by
  induction D generalizing u with
  | nil => exact congrArg (Switching.pad U) (show u=v from h)
  | cons g D ih =>
    obtain ⟨w,hw,h⟩ := h
    exact ⟨_,hw.pad,ih h⟩

end Switching

end QGCT.Cycles
