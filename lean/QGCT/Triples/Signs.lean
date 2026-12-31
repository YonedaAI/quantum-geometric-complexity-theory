module

public import QGCT.Triples.Basis

/-!
# Varying a single literal sign in the nested binary encoding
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

def Sign (s : Bool → Word) := ∃ u v : Word, ∀ b, s b = u ++ b :: v

theorem Sign.left {s : Bool → Word} (h : Sign s) (w : Word) :
    Sign (fun b => w ++ s b) := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨w ++ u,v,fun b => by dsimp only; rw [h,List.append_assoc]⟩

theorem Sign.right {s : Bool → Word} (h : Sign s) (w : Word) :
    Sign (fun b => s b ++ w) := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u,v ++ w,fun b => by dsimp only; rw [h,List.append_assoc]; rfl⟩

theorem Sign.wrap {s : Bool → Word} (h : Sign s) :
    Sign (fun b => delimit (s b)) := by
  obtain ⟨u,v,h⟩ := h
  let g (b : Bool) := [true,b]
  refine ⟨u.flatMap g ++ [true],v.flatMap g ++ [false],fun b => ?_⟩
  simp only [h,delimit,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rfl

theorem Sign.move {s t : Bool → Word} (h : Sign s) (g : Sign t) :
    Shift (s false ++ t true) (s true ++ t false) := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨p,q,g⟩ := g
  exact shift_join ⟨_,_,h false,h true⟩ ⟨_,_,g true,g false⟩

def cell (m i v : ℕ) (c b : Bool) :=
  delimit (code [(address m i,b),(address m v,c)])

theorem cell_sign (m i v : ℕ) (c : Bool) : Sign (cell m i v c) := by
  have h : Sign (fun b => [b]) := ⟨[],[],fun _ => rfl⟩
  unfold Sign cell
  simp only [code_cons,token,Encoding.encProd_apply]
  exact (((h.left _).wrap.right _).wrap)

def base (m j : ℕ) := encCNF (tag m j ++
  (show Formula from [[(0,false),(1,true)],[(0,false),(1,false)],
    [(0,true),(1,true)]]).relabel (address m))

theorem layout (φ : Formula) (j : ℕ) (a b : Bool) :
    word φ j a b = base (size φ) j ++
      ((cell (size φ) 0 1 false (!a) ++ cell (size φ) 2 0 false (a && !b)) ++
        cell (size φ) 2 0 true b) ++ encCNF (tail φ) := by
  rw [word,split,concat,start,concat,base,concat]
  simp only [frame,CNF.relabel,List.map_cons,List.map_nil,clause_cons,Clause.relabel,
    Prod.map_apply,id_eq,cell,List.append_assoc,show encCNF [] = [] from rfl,
    List.append_nil]

theorem lower_edge (φ : Formula) (j : ℕ) :
    Shift (word φ j true false) (word φ j false false) := by
  rw [layout,layout]
  exact (((((cell_sign _ 0 1 false).move (cell_sign _ 2 0 false)).right _).left _).right _)

theorem upper_edge (φ : Formula) (j : ℕ) :
    Shift (word φ j true true) (word φ j true false) := by
  rw [layout,layout,List.append_assoc (cell _ _ _ _ _),List.append_assoc (cell _ _ _ _ _)]
  exact (((((cell_sign _ 2 0 false).move (cell_sign _ 2 0 true)).left _).left _).right _)

theorem long_edge (φ : Formula) (j : ℕ) :
    Shift (word φ j true true) (word φ j false false) := by
  rw [layout,layout]
  exact (((((cell_sign _ 0 1 false).right _).move (cell_sign _ 2 0 true)).left _).right _)

end QGCT.Triples
