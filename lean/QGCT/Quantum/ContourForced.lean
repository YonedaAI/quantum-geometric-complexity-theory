module

public import QGCT.Quantum.ContourEarly
public import QGCT.Quantum.TowerLift

/-!
# Prescribed active assignments leave a variable exceptional exit
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m K k d : ℕ} {C : Circuit signature (m*m) 1} {A X : Finset (Fin (m*m))}
    {π : BitString (m*m) → Prop} {D : Frame C A π} {i j : Fin (m*m)}
    {x y z : BitString (m*m)} {g h q u v : Fin C.size} {b c : Bool}
    {Y H U V B : Finset (Fin C.size)} {S T R : Finset (Fin (m*m))} {J : Finset (Fin m)}

open scoped Classical

namespace ControlledCut

variable (a : D.ControlledCut i U B H)

/-- Even after assigning arbitrary values on S, and the canonical values
on an additional set of contexts R, the exceptional exits must vary on
some projected cube. -/
theorem forced (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hp : Projects π J d) (hi : i ∈ eligible J) (hs : S ⊆ D.active)
    (hr : Disjoint R D.active) (hn : Disjoint S a.labels)
    (hd : a.labels.card + a.pins.card + S.card + R.card ≤ d) (z : BitString (m*m)) :
    ∃ x y, π x ∧ π y ∧ Fixed x z S ∧ Fixed y z S ∧ Fixed x D.z R ∧
      Fixed y D.z R ∧ Varies x y a.labels ∧ ∃ g ∈ H, sig C g y ≠ sig C g x := by
  let T := a.pins ∪ R
  have ht : Disjoint T D.active := disjoint_union_left.mpr ⟨a.free,hr⟩
  let V := a.labels ∪ T ∪ S
  have hv : V.card ≤ d := (card_union_le _ _).trans (by
    have := card_union_le a.labels T
    have : T.card ≤ a.pins.card + R.card := card_union_le _ _
    omega)
  obtain ⟨w,hw⟩ := hp _ hi V
    (mem_union_left _ (mem_union_left _ (mem_insert_self _ _))) hv
  let x : BitString (m*m) := fun j => if j ∈ T then D.z j else if j ∈ S then z j else w j
  have hx : Fixed x D.z T := fun _ h => ite_eq_left h
  have hx' : Fixed x z S := fun _ h =>
    (ite_eq_right (fun e => disjoint_left.mp ht e (hs h))).trans (ite_eq_left h)
  have hy (y) (h : Varies x y a.labels) : π y ∧ sig C D.out y = y i := by
    obtain ⟨py,e⟩ := hw y (by
      intro j hj
      obtain ⟨h₁,h₂⟩ := notMem_union.mp hj
      obtain ⟨h₃,h₄⟩ := notMem_union.mp h₁
      rw [← h _ h₃]
      simp [x,h₄,h₂])
    refine ⟨py,?_⟩
    rw [sig,← D.output]
    change C.eval interpretation y 0 = y i
    rw [hc,single_apply,e]
  obtain ⟨y,h,hh⟩ := a.variation (fun _ e => hx _ (mem_union_left _ e)) hy
  refine ⟨x,y,(hy _ (fun _ _ => rfl)).1,(hy _ h).1,hx',?_,fun _ e =>
    hx _ (mem_union_right _ e),?_,h,hh⟩
  · exact fun _ e => (h _ (disjoint_left.mp hn e)).symm.trans (hx' _ e)
  exact fun _ e => (h _ (fun f => disjoint_left.mp hr e (a.sub f))).symm.trans
    (hx _ (mem_union_right _ e))

variable (e : D.ControlledCut i U B {h})

lemma avoids (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hp : Projects π J d) (hi : i ∈ eligible J) (hs : S ⊆ D.active)
    (hn : Disjoint S e.labels) (p : ℕ)
    (hd : e.labels.card + e.pins.card + S.card + p*K ≤ d)
    (hf : D.FixedAt K S b p (.gate h) c) : False := by
  obtain ⟨R,hr,hr',hv⟩ := hf
  obtain ⟨x,y,px,py,hx,hy,tx,ty,_,g,hg,ne⟩ := e.forced hc hp hi hs
    (disjoint_left.mpr fun _ h => (mem_sdiff.mp (hr h)).2) hn (by omega) (fun _ => b)
  obtain rfl := mem_singleton.mp hg
  exact ne ((hv _ py ty hy).trans (hv _ px tx hx).symm)

end ControlledCut

end QGCT.Quantum.Residual.Frame
