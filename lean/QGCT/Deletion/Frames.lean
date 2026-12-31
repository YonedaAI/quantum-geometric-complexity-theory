module

public import QGCT.Deletion.Cut

/-!
# Deleting one frame, or shortening a frame inside any list
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {x y : Word} {a b : Word} {p q : List Word}

theorem unframe (h : frames x = a :: p) :
    x ≠ [] ∧ undelimit x = a ∧ frames (dropDelimited x) = p := by
  have hn : x ≠ [] := by rintro rfl; simp at h
  rw [frames_of_ne_nil hn,List.cons.injEq] at h
  exact ⟨hn,h⟩

def Shrinks (p q : List Word) :=
  ∀ x, frames x = p → ∃ y, Cut x y ∧ frames y = q

theorem Shrinks.after_one (h : Shrinks p q) (a : Word) : Shrinks (a::p) (a::q) := by
  intro x hx
  obtain ⟨_,ha,hp⟩ := unframe hx
  obtain ⟨y,hy,hq⟩ := h _ hp
  have hn : dropDelimited x ≠ [] := by
    intro hh
    have := hy.length
    rw [hh,List.length_nil] at this
    omega
  have he : x = delimit a ++ dropDelimited x := (full hn).trans (by rw [ha])
  refine ⟨delimit a ++ y,?_,by rw [frames_delimit_append,hq]⟩
  exact he.symm ▸ hy.before (delimit a)

theorem Shrinks.after (h : Shrinks p q) (u : List Word) : Shrinks (u++p) (u++q) := by
  induction u with
  | nil => exact h
  | cons a u ih => exact ih.after_one a

theorem erase_frame (a : Word) (p : List Word) : Shrinks (a::p) p := by
  intro x hx
  obtain ⟨hn,_,hp⟩ := unframe hx
  refine ⟨_,?_,hp⟩
  by_cases he : dropDelimited x = []
  · rw [he]
    exact ⟨[],x,[],hn,by simp,rfl⟩
  exact ⟨[],delimit (undelimit x),_,delimit_ne_nil _,full he,rfl⟩

theorem edit_frame (h : Cut a b) (hb : b ≠ []) (p : List Word) :
    Shrinks (a::p) (b::p) := by
  intro x hx
  obtain ⟨_,ha,hp⟩ := unframe hx
  rw [←ha] at h
  rw [←hp]
  exact cut_head h hb

theorem remove_one (h : frames x = p ++ a :: q) :
    ∃ y, Cut x y ∧ frames y = p ++ q := (erase_frame a q).after p x h

theorem remove_inside (hx : frames x = p ++ a :: q) (h : Cut a b) (hb : b ≠ []) :
    ∃ y, Cut x y ∧ frames y = p ++ b :: q := (edit_frame h hb q).after p x hx
end QGCT.Deletion
