module

public import QGCT.Deletion.Frames

/-!
# Every literal deletion of a nonunit clause lifts to one strict binary cut
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {α : Type} {f : Word → α} {x : Word} {p q : List α} {a : α}

theorem locate (h : (frames x).map f = p ++ a :: q) :
    ∃ u b v, frames x = u ++ b :: v ∧ u.map f = p ∧ f b = a ∧ v.map f = q := by
  obtain ⟨u,w,hw,hp,hq⟩ := List.map_eq_append_iff.mp h
  obtain ⟨b,v,hb,ha,hv⟩ := List.map_eq_cons_iff.mp hq
  exact ⟨u,b,v,by rw [hw,hb],hp,ha,hv⟩

theorem remove_map (h : (frames x).map f = p ++ a :: q) :
    ∃ y, Cut x y ∧ (frames y).map f = p ++ q := by
  obtain ⟨u,b,v,hx,hp,_,hq⟩ := locate h
  obtain ⟨y,hy,he⟩ := remove_one hx
  exact ⟨y,hy,by rw [he,List.map_append,hp,hq]⟩

def lit : Word → Literal ℕ := (Decoder.pair Decoder.nat Decoder.bool).decode
def clause (x : Word) : Clause ℕ := (frames x).map lit
def formula (x : Word) : CNF ℕ := cnfDecoder.decode x

theorem parse (x : Word) : formula x = (frames x).map clause := rfl

theorem erase_clause {p q : CNF ℕ} {C : Clause ℕ} (h : formula x = p ++ C :: q) :
    ∃ y, Cut x y ∧ formula y = p ++ q :=
  remove_map (f:=clause) h

theorem erase_literal {p q : CNF ℕ} {s t : Clause ℕ} {l : Literal ℕ}
    (h : formula x = p ++ (s ++ l :: t) :: q) (hne : s ++ t ≠ []) :
    ∃ y, Cut x y ∧ formula y = p ++ (s ++ t) :: q := by
  rw [parse] at h
  obtain ⟨u,b,v,hx,hp,hc,hq⟩ := locate h
  obtain ⟨b',hb',he⟩ := remove_map (f:=lit) (x:=b) (p:=s) (q:=t) (a:=l) hc
  have hn : b' ≠ [] := by
    rintro rfl
    simp only [frames_nil,List.map_nil] at he
    exact hne he.symm
  obtain ⟨y,hy,hh⟩ := remove_inside hx hb' hn
  refine ⟨y,hy,?_⟩
  change clause b' = s ++ t at he
  rw [parse,hh,List.map_append,List.map_cons,hp,he,hq]

def Split (x y z : Word) := Cut x y ∧ Cut x z ∧
  ∃ (p q : CNF ℕ) (a b : Literal ℕ) (s : Clause ℕ),
    formula x = p ++ (a :: b :: s) :: q ∧
    formula y = p ++ (b :: s) :: q ∧ formula z = p ++ (a :: s) :: q

theorem split_at {p q : CNF ℕ} {s : Clause ℕ} {a b : Literal ℕ}
    (h : formula x = p ++ (a :: b :: s) :: q) : ∃ y z, Split x y z := by
  obtain ⟨y,hy,h1⟩ := erase_literal (s:=[]) (t:=b::s) (l:=a) (p:=p) (q:=q) h (by simp)
  obtain ⟨z,hz,h2⟩ := erase_literal (s:=[a]) (t:=s) (l:=b) (p:=p) (q:=q) h (by simp)
  exact ⟨y,z,hy,hz,p,q,a,b,s,h,h1,h2⟩
end QGCT.Deletion
