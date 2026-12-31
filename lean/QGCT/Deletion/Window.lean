module

public import QGCT.Deletion.Cofinal

/-!
# A decidable test for deleting a single contiguous input block
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

def removes (x y : Word) : Bool :=
  decide (y.length < x.length) &&
    (List.range (x.length+1)).any fun i =>
      decide (x.take i ++ x.drop (i+(x.length-y.length)) = y)

theorem removes_iff (x y : Word) : removes x y = true ↔ Cut x y := by
  simp only [removes,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨hl,i,_,hy⟩
    let d := x.length-y.length
    let l := x.take i
    let v := (x.drop i).take d
    let r := (x.drop i).drop d
    have hx : x = l ++ v ++ r := by
      unfold l v r
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    have he : y = l ++ r := by
      unfold l r d
      rw [List.drop_drop,hy]
    refine ⟨l,v,r,?_,hx,he⟩
    intro hv
    rw [hv,List.append_nil,←he] at hx
    exact hl.ne (congrArg List.length hx.symm)
  intro h
  refine ⟨h.length,?_⟩
  obtain ⟨l,v,r,_,rfl,rfl⟩ := h
  refine ⟨l.length,by simp,?_⟩
  rw [show (l++v++r).length - (l++r).length = v.length by simp;omega]
  rw [←List.length_append, List.drop_left,List.append_assoc,List.take_left]

def thin (x : Word) : Bool := (formula x).all fun C => decide (C.length ≤ 1)
theorem thin_iff (x : Word) : thin x = true ↔ Thin x := by
  simp only [thin,Thin,List.all_eq_true,decide_eq_true_eq]
end QGCT.Deletion
