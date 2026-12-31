module

public import QGCT.Cycles.SatCloudPair

/-!
# Each matched pair differs in one raw bit of the actual encoding
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}

def Edge (x y : Word) :=
  ∃ (u v : Word) (b : Bool), x = u ++ b :: v ∧ y = u ++ (!b) :: v

theorem Edge.left {x y : Word} (h : Edge x y) (a : Word) :
    Edge (a ++ x) (a ++ y) := by
  obtain ⟨u,v,b,rfl,rfl⟩ := h
  exact ⟨a ++ u,v,b,by rw [List.append_assoc],by rw [List.append_assoc]⟩

theorem Edge.right {x y : Word} (h : Edge x y) (a : Word) :
    Edge (x ++ a) (y ++ a) := by
  obtain ⟨u,v,b,rfl,rfl⟩ := h
  exact ⟨u,v ++ a,b,by rw [List.append_assoc];rfl,by rw [List.append_assoc];rfl⟩

theorem Edge.wrap {x y : Word} (h : Edge x y) : Edge (delimit x) (delimit y) := by
  obtain ⟨u,v,b,rfl,rfl⟩ := h
  let g (b : Bool) := [true,b]
  refine ⟨u.flatMap g ++ [true],v.flatMap g ++ [false],b,?_,?_⟩ <;>
    simp only [delimit,List.flatMap_append,List.flatMap_cons,List.append_assoc] <;> rfl

theorem atom_edge (a : ℕ) (b : Bool) :
    Edge (encCNF (atom a b)) (encCNF (atom a (!b))) := by
  have hx : Edge [b] [!b] := ⟨[],[],b,rfl,rfl⟩
  simp only [encCNF,atom,Encoding.encList_singleton,Encoding.encProd_apply]
  exact ((hx.left (delimit (encNat a))).wrap).wrap

theorem series_edge (F G : Fin d → CNF ℕ) (j : Fin d)
    (he : Edge (encCNF (F j)) (encCNF (G j)))
    (hr : ∀ i, i ≠ j → F i = G i) :
    Edge (encCNF (series F)) (encCNF (series G)) := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    have step (f : Fin (d+1) → CNF ℕ) :
        encCNF (series f) = encCNF (f 0) ++ encCNF (series (fun i => f i.succ)) := by
      rw [← concat]
      simp [series,List.ofFn_succ]
    rw [step,step G]
    cases j using Fin.cases with
    | zero =>
      rw [show (fun i : Fin d => F i.succ) = (fun i => G i.succ)
        from funext fun i => hr _ i.succ_ne_zero]
      exact he.right _
    | succ j =>
      rw [hr _ (Ne.symm j.succ_ne_zero)]
      have ht := ih (fun i => F i.succ) (fun i => G i.succ) j he
        (fun i hi => hr _ (mt Fin.succ_inj.mp hi))
      exact ht.left _

theorem varying_edge (k p q : ℕ) (v : BitString r) (u : BitString (k+1)) (j : Fin (k+1)) :
    Edge (varying k p q v u) (varying k p q v (flip j u)) := by
  apply Edge.left
  unfold entries
  apply series_edge _ _ (j.castAdd r)
  · simp only [Fin.append_left,flip,ite_true]
    exact atom_edge ..
  intro i hi
  cases i using Fin.addCases with
  | left i =>
    have h : i ≠ j := fun he => hi (congrArg (Fin.castAdd _) he)
    simp only [Fin.append_left,flip,ite_eq_right h]
  | right i => simp only [Fin.append_right]

theorem panel_injective (p q : ℕ) (x : BitString d) :
    Function.Injective (panel p q x) := by
  intro y z he
  have ht := congrArg cnfDecoder.decode he
  rw [panel_decode,panel_decode] at ht
  have h : CNF.eval (assign x y) (entries y) = true :=
    (eval_series ..).mpr fun i => (eval_atom ..).mpr (at_data x y i)
  rw [List.append_cancel_left ht] at h
  ext i
  have hi := (eval_atom ..).mp ((eval_series ..).mp h i)
  exact (at_data x y i).symm.trans hi

theorem varying_injective (p q : ℕ) (u : BitString r → BitString (k+1)) :
    Function.Injective (fun v => varying k p q v (u v)) := by
  intro v w he
  have hv := panel_injective p q (fun _ => true) he
  ext i
  simpa only [Fin.append_right] using congrFun hv (Fin.natAdd (k+1) i)

end CloudGeometry

end QGCT.Cycles
