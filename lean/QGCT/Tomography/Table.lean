module

public import QGCT.Tomography.Double
public import Mathlib.Data.Set.Finite.List

/-!
# Truncated noncommutative correlation tables

An entry specifies a source, a target and an ordinary word.
Cancellation is checked only within the given horizon.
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

variable {I : Type*}

abbrev Data (I : Type*) := I → I → List Bool → ℂ

abbrev Segment (L : ℕ) := {w : List Bool // w.length ≤ L}

instance segmentFintype (L : ℕ) : Fintype (Segment L) := (List.finite_length_le Bool L).fintype

abbrev Index (I : Type*) (L : ℕ) := I × Segment L

def base (m : Data I) (L : ℕ) : Matrix (Index I L) (Index I L) ℂ :=
  Matrix.of fun i j => m i.1 j.1 (i.2.val.reverse ++ j.2.val)

def bridge (m : Data I) (L : ℕ) (b : Bool) : Matrix (Index I L) (Index I L) ℂ :=
  Matrix.of fun i j => m i.1 j.1 (i.2.val.reverse ++ b :: j.2.val)

def table (A : Experiment E) (x : I → E) : Data I :=
  fun i j w => ⟪x i,run A (x j) w⟫_ℂ

def state (A : Experiment E) (x : I → E) (L : ℕ) (j : Index I L) :=
  run A (x j.1) j.2.val

def Cancels (m : Data I) (N : ℕ) :=
  ∀ i j (u v : List Bool) (b : Bool), u.length + v.length + 2 ≤ N →
    m i j (u ++ b :: b :: v) = m i j (u ++ v)

def Fits (m : Data I) (N : ℕ) (A : Experiment E) (x : I → E) :=
  ∀ i j w, w.length ≤ N → table A x i j w = m i j w

def Possible (m : Data I) (N d : ℕ) :=
  ∃ (A : Experiment (Register d)) (x : I → Register d), Fits m N A x

variable {m : Data I} {N L : ℕ} {x : I → E} {A : Experiment E}

theorem run_append (A : Experiment E) (x : E) (u v : List Bool) :
    run A x (u ++ v) = run A (run A x v) u := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,run,ih,run]

theorem move_left (A : Experiment E) (x y : E) (u v : List Bool) :
    ⟪run A x u,run A y v⟫_ℂ = ⟪x,run A y (u.reverse ++ v)⟫_ℂ := by
  induction u generalizing v with
  | nil => rfl
  | cons b u ih =>
    rw [run,A.symm,show A.op b (run A y v) = run A y (b::v) from rfl,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append]

theorem Fits.cancels (h : Fits m N A x) : Cancels m N := by
  intro i j u v b hl
  rw [← h i j _ (by simp; omega),← h i j _ (by simp; omega),table,table,
    run_append,run,run,A.twice,← run_append]

theorem Fits.base_eq (h : Fits m N A x) (hl : 2*L ≤ N) :
    gram ℂ (state A x L) = base m L := by
  ext i j
  rw [gram_apply,state,state,move_left]
  exact h _ _ _ (by simp; have := i.2.property; have := j.2.property; omega)

theorem Fits.paired (h : Fits m (2*L+1) A x) :
    Mixed (base m L) (bridge m L) A (state A x L) := by
  refine ⟨h.base_eq (by omega),?_⟩
  intro b i j
  change ⟪run A (x i.1) i.2.val,run A (x j.1) (b::j.2.val)⟫_ℂ = _
  rw [move_left]
  exact h _ _ _ (by simp; have := i.2.property; have := j.2.property; omega)

end QGCT.Tomography
