module

public import QGCT.Quantum.CrestCharge
public import QGCT.Quantum.TideRenew

/-!
# Charging the larger of ordinary savings and the controlled cuts
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tide

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m t d K l : ℕ} {C : Circuit signature (m*m) 1} {L T X : Finset (Fin (m*m))}
    {h : Fin C.size} {B F : Finset (Fin m)} {π : BitString (m*m) → Prop}
    {f : Fin (m*m) → Fin C.size} {Y : Finset (Fin C.size)} {D : Frame C (allowed F) π}
    {r q J p : ℕ}

open scoped Classical

def quota (q K : ℕ) := Spire.quota q K + 60*(q*K)

theorem charge
    (a : Available D B l (r+1) K J)
    {X' : Finset (Fin (m*m))} {Y' : Finset (Fin C.size)} {s e : ℕ}
    (b : D.Supply q p X Y X' Y' s e)
    {Y₁ V : Finset (Fin C.size)} {z : BitString (m*m)}
    {g : Fin C.size → Form (Wire (m*m) C.size)} {μ ν : Fin (m*m) → Fin C.size}
    (c : D.Dispatch q (8*p) L T Y₁ V z g μ ν)
    {M : Finset (D.PairedCut q 9)} (o : PairedCut.Packed M)
    (hρ : ∀ a ∈ M, a.mate ≠ back a.pivot) (hq : 100 ≤ q)
    (hb : D.bounded p) (hp : 2 ≤ p) (hK : 32*(8*p)+14 ≤ K)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hj : J+J ≤ m)
    (ht : quota q K ≤ t)
    (hd : d ≤ J) (hs : size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      G.mass.card + 4*D.active.card ≤ D.mass.card + 4*G.active.card +
        12*t*m + 8*reserveSize d l t m ∧
      97*G.mass.card + Supply.defect D q X' Y' s e + T.card + M.card ≤
        97*D.mass.card + 194*t*m + 97*reserveSize d l t m := by
  let Q := Supply.defect D q X' Y' s e + T.card
  -- The earlier issue estimate has coefficient 96. One extra unit pays
  -- for deferring a small family of cuts. Otherwise install that family.
  have hn : poolSize d l t m ≤ reserveSize d l t m := Nat.le_add_right _ _
  have hx := Nat.le.intro (show Spire.quota q K + 60*(q*K) = quota q K from rfl)
  by_cases h : 96*M.card ≤ Q
  · obtain ⟨F',B',π',G,hg,h₁,h₂,h₃⟩ :=
      Crest.charge a b c hb hp hK hc hl hm hj (hx.trans ht) hd hs
    unfold Q at h
    refine ⟨_,_,_,G,hg,h₁,by linarith only [hn,h₂],?_⟩
    linarith only [hn,h,h₃,h₁,Nat.zero_le (t*m),Nat.zero_le (reserveSize d l t m)]
  obtain ⟨F',B',π',G,hg,h₁,h₂,h₃⟩ := renew_pairs a o hρ hc hl hj (by decide) hq
    (by unfold quota Spire.quota at ht;omega) hd hs
  unfold Q at h
  refine ⟨_,_,_,G,hg,h₁,?_,?_⟩
  · linarith only [h₂,Nat.zero_le (t*m),Nat.zero_le (reserveSize d l t m)]
  linarith only [h,h₁,h₃,Nat.zero_le (t*m),Nat.zero_le (reserveSize d l t m)]

end QGCT.Quantum.Residual.Tide
