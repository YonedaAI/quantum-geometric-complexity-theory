module

public import QGCT.Tomography.Freedom

/-!
# One additional layer decides uniqueness at even horizons
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} {A B : Experiment E} {x : I → E} {L N M : ℕ}

def ForcesThrough (A : Experiment E) (x : I → E) (N M : ℕ) :=
  ∀ B : Experiment E, Fits (table A x) N B x → Fits (table A x) M B x

theorem Fits.cut {m : Data I} (h : Fits m N A x) (hl : M ≤ N) : Fits m M A x :=
  fun i j w hw => h i j w (hw.trans hl)

theorem Determines.through (h : Determines A x N) (M : ℕ) : ForcesThrough A x N M := by
  intro B he
  rw [h B he]
  exact fits B x M

theorem ForcesThrough.mono (h : ForcesThrough A x N M) {n m : ℕ} (hn : N ≤ n) (hm : m ≤ M) :
    ForcesThrough A x n m :=
  fun B he => (h B (he.cut hn)).cut hm

theorem same_state
    (h : ∀ c j, B.op c (state A x L j) = A.op c (state A x L j)) :
    state B x (L+1) = state A x (L+1) := by
  suffices Follows B (state A x (L+1)) from trajectory this
  intro i w c hw
  exact h c (i,⟨w,by omega⟩)

theorem same_data (h : state B x L = state A x L) : Fits (table A x) (2*L) B x := by
  apply read_base
  rw [h]
  exact ((fits A x _).base_eq le_rfl)

theorem next_reading (h : state B x L = state A x L)
    (he : Fits (table A x) (2*L+1) B x) (b : Bool) (i j : Index I L) :
    ⟪state A x L i,B.op b (state A x L j)⟫_ℂ =
    ⟪state A x L i,A.op b (state A x L j)⟫_ℂ := by
  have ht := he.paired.2 b i j
  rw [h] at ht
  exact ht.trans ((fits A x _).paired.2 b i j).symm

variable [Fintype I]

theorem full_of_next (h : ForcesThrough A x (2*(L+1)) (2*(L+1)+1)) :
    FullStep A x L := by
  intro b
  apply le_antisymm (branch_le ..)
  rw [← state_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hh (flag : Bool) := same_state (variant_agrees A x L b flag)
  have he (flag : Bool) := next_reading (hh flag) (h _ (same_data (hh flag))) b j j
  have hx := (he false).trans (he true).symm
  rw [variant_on,variant_on] at hx
  exact distinguishes (gate_le A x L b) _ hx

theorem even_next : ForcesThrough A x (2*(L+1)) (2*(L+1)+1) ↔ Determines A x (2*(L+1)) :=
  ⟨fun h => (full_of_next h).determines,fun h => h.through _⟩

theorem even_unique : Determines A x (2*(L+1)) ↔ FullStep A x L :=
  ⟨fun h => full_of_next (h.through _),FullStep.determines⟩

end QGCT.Tomography
