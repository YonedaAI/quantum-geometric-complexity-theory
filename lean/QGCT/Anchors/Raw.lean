module

public import QGCT.Anchors.Shape

/-!
# The forced opposite answers differ at one actual bit of the encoding
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

def root (k : ℕ) (v : BitString r) (u : BitString (k+1)) := source (Fin.append u v)

theorem layout (k : ℕ) (v : BitString r) : Layout (root k v) := by
  change Layout (fun u => root k v u)
  simp only [root,source,header,concat,List.append_assoc]
  refine append_layout ?_ (constant_layout _ _) (fun u => fixed_size _)
  unfold fixedBits
  apply series_layout (m := pairLength (k+1+r))
  · intro i
    cases i using Fin.addCases with
    | left i =>
      refine ⟨i,fun u w h => ?_⟩
      simp only [Fin.append_left,h]
    | right i =>
      exact ⟨0,fun _ _ _ => by simp only [Fin.append_right]⟩
  intro u i
  exact pin_size i _

theorem pin_edge (d i : ℕ) (b : Bool) :
    Edge (encCNF (pin d i b)) (encCNF (pin d i (!b))) := by
  have he : Edge [b] [!b] := ⟨[],[],b,rfl,rfl⟩
  rw [pin,pin,clause_cons,clause_cons,code_cons,code_cons (data d i,!b)]
  unfold token
  simp only [Encoding.encProd_apply]
  exact (((he.left _).wrap.right _).wrap.right _)

theorem twins (k : ℕ) (v : BitString r) (u : BitString (k+1)) (j : Fin (k+1)) :
    Edge (root k v u) (root k v (Cycles.CloudGeometry.flip j u)) := by
  simp only [root,source,header,concat]
  apply Edge.right
  apply Edge.right
  unfold fixedBits
  apply series_edge _ _ (j.castAdd r)
  · simp only [Fin.append_left,Cycles.CloudGeometry.flip]
    exact pin_edge _ _ _
  intro i hi
  cases i using Fin.addCases with
  | left l =>
    have h : l ≠ j := fun he => hi (by rw [he])
    simp only [Fin.append_left,Cycles.CloudGeometry.flip,ite_eq_right h]
  | right l => simp only [Fin.append_right]

theorem opposite (v : BitString r) (j : Fin (k+1)) (u : BitString (k+1)) :
    root k v (Cycles.CloudGeometry.flip j u) ∈ sat.language ↔ root k v u ∉ sat.language := by
  simp only [root,truth,parity_append,parity_flip]
  cases bitParity u <;> cases bitParity v <;> decide

theorem collision (h : Threshold f (span (k+1+r)) k) (v : BitString r) :
    ∃ u j, Pair f (root k v) u j := by
  obtain ⟨j,u,he⟩ := h.edge (layout k v) (fun _ => source_size _)
  by_cases hu : root k v u ∈ sat.language
  · exact ⟨u,j,hu,mt (opposite v j u).mp (not_not.mpr hu),he⟩
  exact ⟨Cycles.CloudGeometry.flip j u,j,(opposite v j u).mpr hu,
    by rwa [flip_twice _ _],by rw [flip_twice _ _];exact he.symm⟩
end QGCT.Anchors
