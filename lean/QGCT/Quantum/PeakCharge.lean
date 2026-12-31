module

public import QGCT.Quantum.RidgeCharge
public import QGCT.Quantum.CliffInstall

/-!
# Paying for deferred screening after a first local assignment
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Peak

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m t d K l : ℕ} {C : Circuit signature (m*m) 1} {L T X : Finset (Fin (m*m))}
    {h : Fin C.size} {B F : Finset (Fin m)} {π : BitString (m*m) → Prop}
    {f : Fin (m*m) → Fin C.size} {Y : Finset (Fin C.size)} {D : Frame C (allowed F) π}
    {r q J p : ℕ}

open scoped Classical

open QGCT.Quantum.Residual.Spire (quota)

theorem charge
    (a : Available D B l (r+1) K J)
    {X' : Finset (Fin (m*m))} {Y' : Finset (Fin C.size)} {s e : ℕ}
    (b : D.Supply q p X Y X' Y' s e)
    {Y₁ V : Finset (Fin C.size)} {z : BitString (m*m)}
    {g : Fin C.size → Form (Wire (m*m) C.size)} {μ ν : Fin (m*m) → Fin C.size}
    (c : D.Dispatch q (8*p) L T Y₁ V z g μ ν)
    {R : Finset (Fin (m*m))} {ρ : Fin (m*m) → Fin (m*m)}
    (hR : D.Interlocks q 9 ρ f R)
    {M : Finset (Fin (m*m))} (o : D.Probe q p M) (hbound : D.Bound p)
    (hb : D.bounded p) (hp : 2 ≤ p) (hK : 32*(8*p)+14 ≤ K)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hj : J+J ≤ m)
    (ht : quota q K ≤ t)
    (hd : d ≤ J) (hs : size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      G.mass.card + 4*D.active.card ≤ D.mass.card + 4*G.active.card +
        12*t*m + 8*poolSize d l t m ∧
      193*G.mass.card + Supply.defect D q X' Y' s e + T.card + R.card + M.card ≤
        193*D.mass.card + 33*t*m + 193*poolSize d l t m := by
  let Q := Supply.defect D q X' Y' s e + T.card + R.card
  -- The earlier issue estimate has coefficient 192. One extra unit pays
  -- for deferring a small probe family. Otherwise install that family.
  by_cases h : 192*M.card ≤ Q
  · obtain ⟨F',B',π',G,hg,h₁,h₂,h₃⟩ :=
      Ridge.charge a b c hR hb hp hK hc hl hm hj ht hd hs
    unfold Q at h
    exact ⟨_,_,_,G,hg,h₁,h₂,by linarith only [h,h₃,Nat.zero_le (t*m)]⟩
  obtain ⟨E,ho,ha,hb',hp',hsub,hx,hy,hi⟩ :=
    o.install a.standard a.aligned hb hbound hp (show 32*p+14 ≤ K by omega)
  have a' : Available E B l (r+1) K J :=
    ⟨a.lift,a.stock,a.points,hsub.trans a.active,ho,ha,hp',hb',a.pos⟩
  obtain ⟨F',B',π',G,hg,h₁,h₂,h₃⟩ := Ridge.renew_interlocks a' hi hc hl hm hj
    (by unfold quota pathBudget at ht;omega) hd hs
  unfold Q at h
  refine ⟨_,_,_,G,hg,by omega,?_,?_⟩
  · linarith only [h₂,h₃,hx,hy,Nat.zero_le (poolSize d l t m)]
  linarith only [h,h₁,hy,Nat.zero_le (t*m),Nat.zero_le (poolSize d l t m)]

end QGCT.Quantum.Residual.Peak
