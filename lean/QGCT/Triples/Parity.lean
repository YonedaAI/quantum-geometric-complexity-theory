module

public import QGCT.Triples.Signs

/-!
# Sharpness of distance two for full-input colorings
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

def bit (x : Word) := decide (0 < x.countP id % 2)

theorem bit_time : ComputableInPolyTime bit encBits encBool := by
  open ComputableInPolyTime in
    have h : ComputableInPolyTime (fun x : Word => x.countP id) encBits encUnary := by
      fun_prop
    exact unary_lt' (const 0) (unary_mod' h (const 2))

theorem bit_proper (h : Edge x y) : bit x ≠ bit y := by
  obtain ⟨u,v,b,rfl,rfl⟩ := h
  cases b <;> simp [bit,List.countP_append] <;> omega

theorem Shift.balanced (h : Shift x y) :
    x.length = y.length ∧ x.countP id = y.countP id ∧ bit x = bit y := by
  obtain ⟨u,v,w,rfl,rfl⟩ := h
  simp [bit,List.countP_append,add_assoc,add_comm,add_left_comm]

theorem Shift.two (h : Shift x y) : ¬ Edge x y ∧ ∃ z, Edge x z ∧ Edge z y := by
  refine ⟨fun he => bit_proper he h.balanced.2.2,?_⟩
  obtain ⟨u,v,w,rfl,rfl⟩ := h
  exact ⟨u ++ true :: (v ++ true :: w),⟨u,_,false,rfl,rfl⟩,
    ⟨u ++ true :: v,w,true,by simp,by simp⟩⟩
end QGCT.Triples
