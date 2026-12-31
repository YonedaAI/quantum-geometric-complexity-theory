module

public import QGCT.First.Codes

/-!
# Removing one contiguous block from an arbitrary framed input
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

abbrev Word := List Bool

/-- One nonempty contiguous deletion. -/
def Cut (x y : Word) : Prop :=
  ∃ l v r : Word, v ≠ [] ∧ x = l ++ v ++ r ∧ y = l ++ r

variable {x y : Word}

theorem Cut.length (h : Cut x y) : y.length < x.length := by
  obtain ⟨l,v,r,hv,rfl,rfl⟩ := h
  have := List.length_pos_of_ne_nil hv
  simp only [List.length_append]
  omega

theorem Cut.sublist (h : Cut x y) : y.Sublist x := by
  obtain ⟨l,v,r,_,rfl,rfl⟩ := h
  exact (List.sublist_append_left l v).append_right _

theorem Cut.before (h : Cut x y) (p : Word) : Cut (p++x) (p++y) := by
  obtain ⟨l,v,r,hn,rfl,rfl⟩ := h
  exact ⟨p++l,v,r,hn,by simp [List.append_assoc],by simp [List.append_assoc]⟩

theorem Cut.after (h : Cut x y) (s : Word) : Cut (x++s) (y++s) := by
  obtain ⟨l,v,r,hn,rfl,rfl⟩ := h
  exact ⟨l,v,r++s,hn,by simp [List.append_assoc],by simp [List.append_assoc]⟩

theorem tag_ne (h : x ≠ []) : First.tag x ≠ [] := by
  cases x
  · contradiction
  exact List.cons_ne_nil _ _

theorem tag_app (x y : Word) : First.tag (x++y) = First.tag x ++ First.tag y :=
  List.flatMap_append

theorem Cut.tagged (h : Cut x y) : Cut (First.tag x) (First.tag y) := by
  obtain ⟨l,v,r,hn,rfl,rfl⟩ := h
  exact ⟨First.tag l,First.tag v,First.tag r,tag_ne hn,by rw [tag_app,tag_app],tag_app _ _⟩

theorem full : ∀ {w : Word}, dropDelimited w ≠ [] →
    w = delimit (undelimit w) ++ dropDelimited w
  | [], h => False.elim (h rfl)
  | [true], h => False.elim (h rfl)
  | false :: _, _ => rfl
  | true :: b :: w, h => congrArg (fun z => true :: b :: z) (full (w:=w) h)

theorem tail_form : ∀ w : Word, ∃ z, w = First.tag (undelimit w) ++ z ∧
    undelimit z = [] ∧ dropDelimited z = dropDelimited w
  | [] => ⟨[],rfl,rfl,rfl⟩
  | [true] => ⟨[true],rfl,rfl,rfl⟩
  | false :: v => ⟨false::v,rfl,rfl,rfl⟩
  | true :: b :: w => by
    obtain ⟨z,h,hz,hd⟩ := tail_form w
    exact ⟨z,congrArg (fun t => true :: b :: t) h,hz,hd⟩

theorem tag_suffix (x z : Word) : undelimit (First.tag x ++ z) = x ++ undelimit z ∧
    dropDelimited (First.tag x ++ z) = dropDelimited z := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih => exact ⟨congrArg (b :: ·) ih.1,ih.2⟩

theorem cut_head (h : Cut (undelimit x) y) (hy : y ≠ []) :
    ∃ x', Cut x x' ∧ frames x' = y :: frames (dropDelimited x) := by
  obtain ⟨z,hx,hz,hd⟩ := tail_form x
  have hp := h.tagged.after z
  rw [←hx] at hp
  refine ⟨_,hp,?_⟩
  rw [frames_of_ne_nil (by simp [tag_ne hy]),(tag_suffix _ _).1,(tag_suffix _ _).2,hz,hd,List.append_nil]

end QGCT.Deletion
