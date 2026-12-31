module

public import QGCT.Quantum.CrestRenew
public import QGCT.Quantum.SpireCharge

/-!
# Balancing the two kinds of packet and the stock of labels
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Crest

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
      96*G.mass.card + Supply.defect D q X' Y' s e + T.card ≤
        96*D.mass.card + 16*t*m + 96*poolSize d l t m := by
  let Q := Supply.defect D q X' Y' s e
  have ht' : K + 2*pathBudget q K ≤ t := by unfold quota at ht;omega
  by_cases h : T.card ≤ Q
  · obtain ⟨F',B',π',G,hg,h₁,h₂,h₃⟩ :=
      Spire.charge a b hb hp (by omega) hc hl hm hj ht hd hs
    refine ⟨_,_,_,G,hg,h₁,?_,?_⟩
    · linarith only [h₂,Nat.zero_le (t*m),Nat.zero_le (poolSize d l t m)]
    unfold Q at h
    linarith only [h₃,h]
  have hu : p ≤ 8*p := by omega
  obtain ⟨E,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hf⟩ := c.install a.standard a.aligned
    (fun g => (hb g).trans hu) (fun g => (b.strong.bound g).trans hu) (hp.trans hu) hK
  have ha : Available E B l (r+1) K J :=
    ⟨a.lift,a.stock,a.points,h₅.trans a.active,h₁,h₂,h₄,h₃,a.pos⟩
  obtain ⟨F',B',π',G,hg,h₈,h₉,h₁₀⟩ := renew_passes ha hf hc hl hj ht' hd hs
  have hcov : V.card ≤ 2*T.card := c.reserve ▸ cover_card
  have hcost := c.cost
  have hpair := c.paired
  rw [← c.reserve] at h₁₀
  unfold Q at h
  refine ⟨_,_,_,G,hg,by omega,?_,?_⟩
  · linarith only [h₆,h₇,h₉,h₁₀,hcost]
  omega

end QGCT.Quantum.Residual.Crest
