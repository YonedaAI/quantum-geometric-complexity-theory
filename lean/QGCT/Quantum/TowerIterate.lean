module

public import QGCT.Quantum.TowerSettle

/-!
# Iterating local edits and promised revisions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {C : Circuit signature (m*m) 1}
    {S X : Finset (Fin (m*m))} {g h : Fin C.size}
    {B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop}
    {Y : Finset (Fin C.size)}

open scoped Classical

variable {D : Frame C (allowed F) π} {r J p : ℕ}

/-- The number of revision rounds and the pressure precision can be chosen
independently. Only their finite size conditions affect the cutoff. -/
theorem iterate (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : k ≤ m)
    (a : Available D B l r P (radius k l r P))
    (h : enough m k r (radius k l r P)) :
    surcharge k r D.active.card D.mass.card C.size m := by
  induction r generalizing P B F π D with
  | zero => simp [surcharge]
  | succ r ih =>
    let K := canopyBound k P
    let t := quota k K
    let d := radius k l r (budget (k*K) K t)
    let J := floorSize k l K d
    let s := size (spread d l t) t
    change Available D B l (r+1) P J at a
    change enough m k (r+1) J at h
    have hJ : J = K + room (request k K) + s + d + t + count s t + 1 := rfl
    have h₁ : J+J ≤ m := h.1
    have h₂ : 1 ≤ m := hk.trans hm
    have h₃ : k ≤ m*m := hm.trans (Nat.le_mul_of_pos_left _ h₂)
    have h₄ : P ≤ K := le_canopyBound _ _
    have h₅ : B.card ≤ K := a.points.trans h₄
    obtain ⟨G,p,X,Y,stop,hp,hcost⟩ :=
      canopyReach a.standard a.aligned a.bounded a.bound a.pos k (by decide : 2 ≤ 2)
    change p ≤ K at hp
    have hu : k*G.pressure X Y ≤ 14*C.size+k := by
      have := card_le_card D.mass_live
      have := D.live_le
      unfold potential at hcost
      omega
    have hp' : Projects π B (request k K) :=
      a.lift.projects (by omega) (by omega)
    have hshape := stop.ready hc hp' a.active hp hk hu
    have hsub := stop.active.trans a.active
    have hr := stop.dense_on (k:=k*K) hc hp' hsub
      (by unfold request; have := Nat.mul_le_mul_left (k*K) hp;omega)
    have state : Available G B l (r+1) K J :=
      ⟨a.lift,a.stock,h₅,hsub,stop.standard,stop.aligned,
       fun g => (stop.bound g).trans hp,fun g => (stop.bounded g).trans hp,stop.positive.trans hp⟩
    obtain ⟨F',B',π',E,b,hb,ha,he⟩ := renew (d:=d) (t:=t) state hr.toRegular hc hl h₂ h₁
      le_rfl (by omega) (by change s ≤ J;omega)
    have hv : G.mass.card ≤ D.mass.card := by
      have := card_le_card stop.active
      have := stop.price
      omega
    exact settle stop.price hv hb hshape ha he h₃ (h.bill (by omega))
      (h.reserve h₂ (by change count s t ≤ J;omega))
      (ih b (h.next (d:=d) (by omega)))

end QGCT.Quantum.Residual.Tower
