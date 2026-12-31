module

public import QGCT.Joint.Cut

/-!
# Place parity controls exact erasure to the inaccessible side
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {A E : Type*} [Fintype A] [Fintype E] {V : E → Matrix A (Sector f n b) ℂ}
open TensorPricing

def erased (I : Type*) [DecidableEq I] (i : I) : Matrix Unit I ℂ :=
  Matrix.single () i 1

theorem erase_encoding {I : Type*} [Fintype I] [DecidableEq I] : Encodes (erased I) := by
  unfold Encodes
  ext i j
  rw [Matrix.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp [erased,Matrix.single_apply,Matrix.one_apply]
  intro k _ h
  simp [erased,h]

theorem fits_even {P : Place k} (hP : Even (degree P)) :
    Fits k p P f n b 1 := by
  refine ⟨Unit,Sector f n b,inferInstance,inferInstance,erased _,erase_encoding,
    fun x _ => ?_,by simp⟩
  rw [even k p hP]
  exact ⟨1,fun _ => by simp⟩

/-- At any fixed place, a classical label can leave unbounded boundary
dimension only if the odd sign is visible. The conclusion at even places
holds for every possible classical bit. -/
theorem parity {P : Place k} :
    Fits k p P f n b 1 ↔ Even (degree P) ∨ width f n b = 1 := by
  rcases Nat.even_or_odd (degree P) with he|ho
  · exact iff_of_true (fits_even k p he) (.inl he)
  rw [fits_iff k p ho,or_iff_right (Nat.not_even_iff_odd.mpr ho)]
  have hw : 0 < width f n b := Fintype.card_pos
  omega
end QGCT.Joint
