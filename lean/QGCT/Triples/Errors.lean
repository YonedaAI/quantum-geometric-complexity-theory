module

public import QGCT.Triples.Protect

/-!
# A whole class exhibits the same direction of failure
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

namespace Slice
variable {A : Test} {φ : Formula} {S : Finset ℕ} {i j : ℕ} {E : Finset Word}

def rejected (C : Slice A f φ S) := if C.color then C.neg else C.pos

theorem wrong (C : Slice A f φ S) (hi : i ∈ S) :
    ¬Right {x | f x = true} (reading A φ C.rejected i) := by
  unfold rejected
  by_cases h : C.color = true
  · rw [ite_eq_left h]
    exact fun hr => C.falsehood i (hr.mp ((C.off i hi).trans h))
  rw [ite_eq_right h]
  exact fun hr => h ((C.on i hi).symm.trans (hr.mpr (C.truth i)))

structure Failure (C : Slice A f φ S) (i : ℕ) (x y z : Word) : Prop where
  source : Anchors.LocalFault {x | f x = true} (size φ+5)
    (A.start (size φ) i C.rejected.1 C.rejected.2) (reading A φ C.rejected i) x y z
  value : f x = C.color
  contrary : f x ≠ (f y || f z)
  detected : conflict x y z (f x) (f y) (f z) = true
  adjacent : Adjacent (delta (size φ+5)) x y z

theorem failure (C : Slice A f φ S) (h : φ.IsExactThreeDistinct)
    (hc : Calibrated {x | f x = true}) (hi : i ∈ S) :
    ∃ x y z, Failure C i x y z := by
  have hw := C.wrong hi
  rw [reading,A.layout] at hw
  let H := A.start (size φ) i C.rejected.1 C.rejected.2
  obtain ⟨x,y,z,hz⟩ := Anchors.ordered_prefix hc H [] (tail φ)
    (by rw [List.append_nil];exact A.shape _ _ _ _) (reg_tail h) (by simpa using hw)
  rw [List.append_nil,show encCNF (H ++ tail φ) = reading A φ C.rejected i
    from (A.layout ..).symm] at hz
  refine ⟨x,y,z,hz,?_,?_,hz.breach.executable,hz.breach.1.adjacent⟩
  · have hf : f (reading A φ C.rejected i) = C.color := by
      unfold rejected
      split
      · exact C.off _ hi
      exact C.on _ hi
    exact (Bool.eq_iff_iff.mpr hz.answer).trans hf
  exact fun he => hz.breach.2 (by simp [he])

theorem Failure.tagged {C : Slice A f φ S} (h : Failure C i x y z) {w : Word}
    (hw : w ∈ [x,y,z]) : region A φ i w := by
  refine ⟨C.rejected.1,C.rejected.2,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact h.source.first
  · exact h.source.second
  exact h.source.third
end Slice
end QGCT.Triples
