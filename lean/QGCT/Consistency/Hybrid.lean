module

public import QGCT.Consistency.Propagation

/-!
# A uniform polynomial boundary calibration

Each candidate retains all its answers outside width two. At width
two it delegates to the fixed reference language already certified
by CSLib. This operation stays inside the enumeration of polynomial
programs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open UniformDiagonalization

namespace Width

variable {f : Word → Bool} {u v w : Term} {s t : Formula}

def binaryTest (φ : Formula) := φ.all fun C => decide (C.length ≤ 2)

theorem binaryTest_iff (x : Word) : binaryTest (formula x) = true ↔ Binary x := by
  simp [binaryTest,Binary]

theorem binaryTest_poly : ComputableInPolyTime binaryTest encCNF encBool := by
  fun_prop [binaryTest]

def hybrid (F : Set Word) := {x | if Binary x then x ∈ reference else x ∈ F}

theorem hybrid_calibrated (F : Set Word) : Calibrated (hybrid F) := by
  intro x hx
  simpa [Right,hybrid,hx] using reference_calibrated x hx

theorem hybrid_outside (hn : ¬ Binary x) : x ∈ hybrid F ↔ x ∈ F := by simp [hybrid,hn]

theorem hybrid_poly (hp : F ∈ P encBits) : hybrid F ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := hp
  obtain ⟨g,hg,hh⟩ := reference_poly
  have h : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
  refine ⟨_,(binaryTest_poly.comp h).ite' hg hf,?_⟩
  intro x
  by_cases hx : Binary x <;> simp [hybrid,binaryTest_iff,hx,he,hh]

theorem hybrid_index (i b : ℕ) :
    ∃ j ≥ b, Uniform.Search.base j = hybrid (Uniform.Search.base i) :=
  exists_setOf_pIndexed_eq (hybrid_poly (Uniform.Search.base_poly i)) b

theorem hybrid_price (i : ℕ) (hm : 315 ≤ m) :
    (m-299)^2 ≤ 32*Catalog.Split.price (hybrid (Uniform.Search.base i)) m :=
  (hybrid_calibrated _).price hm


end Width

end QGCT.Consistency
