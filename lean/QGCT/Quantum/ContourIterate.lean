module

public import QGCT.Quantum.ContourSettleStep

/-!
# Iterated restoration at the chamber coefficient
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Contour

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {C : Circuit signature (m*m) 1} {S T X : Finset (Fin (m*m))}
    {g h : Fin C.size} {B F : Finset (Fin m)} {π : BitString (m*m) → Prop}
    {Y : Finset (Fin C.size)} {D : Frame C (allowed F) π} {r J p : ℕ}

open scoped Classical

/-- The number of revision rounds and the pressure precision can be chosen
independently. Only their finite size conditions affect the cutoff. -/
theorem iterate (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : k ≤ m)
    (a : Available D B l r P (Crest.radius k l r P))
    (h : enough m k r (Crest.radius k l r P)) :
    bound k r D.active.card D.mass.card C.size m := by
  induction r generalizing P B F π D with
  | zero => simp [bound]
  | succ r ih =>
    let K := Crest.cap k P
    let t := Spire.quota (k*K) K
    let d := Crest.radius k l r (budget (k*K) K t)
    let J := Crest.floorSize k l K d
    let s := size (spread d l t) t
    change Available D B l (r+1) P J at a
    change enough m k (r+1) J at h
    have hJ : J = K + room (request k K) + s + d + t + count s t + 1 := rfl
    have h₁ : J+J ≤ m := h.1
    have h₂ : 1 ≤ m := hk.trans hm
    have h₃ : k*m ≤ m*m := Nat.mul_le_mul_right m hm
    have h₄ : P ≤ K := by
      have := le_branchBound k P
      unfold K Crest.cap
      omega
    have h₅ : B.card ≤ K := a.points.trans h₄
    obtain ⟨G,p,X,Y,stop,hp,hcost⟩ :=
      branchReach a.standard a.aligned a.bounded a.bound a.pos k
    have hK : 32*(8*p)+14 ≤ K := by unfold K Crest.cap;omega
    have hu' : p ≤ K := by omega
    have hu : k*G.pressure X Y ≤ 14*C.size+k := by
      have := card_le_card D.mass_live
      have := D.live_le
      unfold potential at hcost
      omega
    have hp' : Projects π B (request k K) :=
      a.lift.projects (by omega) (by omega)
    have hsub := stop.active.trans a.active
    obtain ⟨S,T,U,V,z,pack,hr⟩ := stop.extract (k:=k*K) hc hp' hsub
      (by unfold request;have := Nat.mul_le_mul_left (k*K) hu';omega)
    obtain ⟨X',Y',s',e,hb',hfort⟩ := clear_reserve stop.wide pack hr
    have hlarge : 100 ≤ K := by have := stop.positive;omega
    obtain ⟨S',T',U',V',z',f',μ,ν,R,ρ,φ,L,op,hR,o,hshape⟩ := stop.contour hb' hfort hc hp'
      a.active (by omega) hlarge hk h₂ hu
    have state : Available G B l (r+1) K J :=
      ⟨a.lift,a.stock,h₅,hsub,stop.standard,stop.aligned,
       fun g => (stop.bound g).trans hu',fun g => (stop.bounded g).trans hu',stop.positive.trans hu'⟩
    obtain ⟨F',B',π',E,b,hb,ha,he⟩ :=
      charge (d:=d) (t:=t) state hb' op hR o (hlarge.trans (Nat.le_mul_of_pos_left K hk)) stop.bounded stop.positive hK hc hl h₂ h₁
      le_rfl (by omega) (by change s ≤ J;omega)
    have hv : G.mass.card ≤ D.mass.card := by
      have := card_le_card stop.active
      have := stop.price
      omega
    exact settle stop.price hv hb hshape ha (by simpa only [Nat.add_assoc] using he) h₃ (h.bill (by omega))
      (Branch.bills h h₂ (by change count s t ≤ J;omega))
      (ih b (h.next (d:=d) (by omega)))

end QGCT.Quantum.Residual.Contour
