module

public import QGCT.Quantum.SpireShape
public import QGCT.Quantum.SpireRenew

/-!
# Collecting the largest of the four available payments
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Spire

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m t d K l : ℕ} {C : Circuit signature (m*m) 1} {L T X : Finset (Fin (m*m))}
    {h : Fin C.size} {B F : Finset (Fin m)} {π : BitString (m*m) → Prop}
    {f : Fin (m*m) → Fin C.size} {Y : Finset (Fin C.size)} {D : Frame C (allowed F) π}
    {r q J p : ℕ}

open scoped Classical

def quota (q K : ℕ) := K + 2*pathBudget q K + 6*(q*K) + 6*K

theorem charge
    (a : Available D B l (r+1) K J)
    {X' : Finset (Fin (m*m))} {Y' : Finset (Fin C.size)} {s e : ℕ}
    (b : D.Supply q p X Y X' Y' s e)
    (hb : D.bounded p) (hp : 2 ≤ p) (hK : 12*(2*p+1)+2 ≤ K)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hj : J+J ≤ m)
    (ht : quota q K ≤ t)
    (hd : d ≤ J) (hs : size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      G.mass.card + 4*D.active.card ≤ D.mass.card + 4*G.active.card +
        10*t*m + 4*poolSize d l t m ∧
      48*G.mass.card + Supply.defect D q X' Y' s e ≤
        48*D.mass.card + 8*t*m + 48*poolSize d l t m := by
  let Q := Supply.defect D q X' Y' s e
  have ht' : K + 2*pathBudget q K ≤ t := by unfold quota at ht;omega
  by_cases h : Q ≤ 4*s
  · obtain ⟨A,T,U,V,z,hp',rfl⟩ := b.shared
    obtain ⟨E,h₁,h₂,h₃,h₄,h₅,h₆,h₇,f,hf,hinj⟩ :=
      hp'.install a.standard a.aligned hb b.strong.bound hp hK
    have ha : Available E B l (r+1) K J :=
      ⟨a.lift,a.stock,a.points,h₅.trans a.active,h₁,h₂,h₄,h₃,a.pos⟩
    have hmult (L) (hL : L ⊆ T) : L.card ≤ 1*(L.image f).card := by
      rw [card_image_of_injOn (hinj.mono hL),one_mul]
    obtain ⟨F',B',π',G,hg,h₈,h₉,h₁₀⟩ := renew_routes ha hf hmult hc hl hm hj ht' hd hs
    refine ⟨_,_,_,G,hg,by omega,?_,?_⟩
    · linarith only [h₆,h₇,h₉,h₁₀]
    unfold Q at h
    linarith only [h,h₇,h₈,Nat.zero_le T.card,Nat.zero_le (t*m),Nat.zero_le (poolSize d l t m)]
  by_cases h' : Q ≤ 4*e
  · obtain ⟨A,T,U,V,z,f,μ,hp',rfl⟩ := b.groups
    obtain ⟨E,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hf⟩ :=
      hp'.install a.standard a.aligned hb b.strong.bound hp hK
    have ha : Available E B l (r+1) K J :=
      ⟨a.lift,a.stock,a.points,h₅.trans a.active,h₁,h₂,h₄,h₃,a.pos⟩
    have hmult (L) (hL : L ⊆ T) : L.card ≤ 1*(L.image μ).card := by
      rw [card_image_of_injOn (hp'.distinct.mono hL),one_mul]
    obtain ⟨F',B',π',G,hg,h₈,h₉,h₁₀⟩ := renew_routes ha hf hmult hc hl hm hj ht' hd hs
    refine ⟨_,_,_,G,hg,by omega,?_,?_⟩
    · linarith only [h₆,h₇,h₉,h₁₀]
    unfold Q at h'
    linarith only [h',h₇,h₈,Nat.zero_le T.card,Nat.zero_le (t*m),Nat.zero_le (poolSize d l t m)]
  by_cases hu : Q ≤ 4*(D.blocked q).card
  · have hv : K + 6*(q*K)+6*K ≤ t := by unfold quota at ht;omega
    obtain ⟨F',B',π',G,hg,h₁,h₂,h₃⟩ := renew_returns a hc hl hm hj hv hd hs
    refine ⟨_,_,_,G,hg,h₁,?_,?_⟩
    · linarith only [h₁,h₂,Nat.zero_le (t*m),Nat.zero_le (poolSize d l t m)]
    unfold Q at hu
    linarith only [hu,h₃]
  have hv : Supply.defect D q X' Y' s e ≤ 4*(D.readyLabels q X' Y').card := by
    unfold Q Supply.defect at h h' hu
    unfold Supply.defect
    omega
  obtain ⟨F',B',π',G,hg,h₁,h₂,h₃⟩ := renew a b.strong.toRegular hc hl hm hj ht' hd hs
  refine ⟨_,_,_,G,hg,h₁,?_,?_⟩
  · linarith only [h₁,h₂,Nat.zero_le (t*m),Nat.zero_le (poolSize d l t m)]
  linarith only [hv,h₃,h₁,Nat.zero_le (poolSize d l t m)]

end QGCT.Quantum.Residual.Spire
