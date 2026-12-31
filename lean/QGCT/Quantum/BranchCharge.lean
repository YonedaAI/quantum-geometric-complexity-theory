module

public import QGCT.Quantum.BranchShape

/-!
# Recovering four payments per retired shared input

If the packed inputs outnumber ordinary singletons, retire one
input of each pair and then transmit the other through its own
reader. Otherwise charge the ordinary singletons directly.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Branch

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m t d K l : ℕ} {C : Circuit signature (m*m) 1} {L S T X : Finset (Fin (m*m))}
    {h : Fin C.size} {B F : Finset (Fin m)} {π : BitString (m*m) → Prop}
    {f : Fin (m*m) → Fin C.size} {Y : Finset (Fin C.size)} {D : Frame C (allowed F) π}
    {r q J p : ℕ}

open scoped Classical

theorem charge
    (a : Available D B l (r+1) K J) {U V : Finset (Fin C.size)} {z : BitString (m*m)}
    (b : D.Cluster q p S T U V z) (hr : D.Regular q p (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)))
    (hb : D.bounded p) (hp : 2 ≤ p) (hK : 12*(2*p+1)+2 ≤ K)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hj : J+J ≤ m)
    (ht : K + 2*pathBudget q K ≤ t)
    (hd : d ≤ J) (hs : size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      G.mass.card + 4*D.active.card ≤ D.mass.card + 4*G.active.card +
        10*t*m + 4*poolSize d l t m ∧
      8*G.mass.card + ((D.readyLabels q (X ∪ (S ∪ T)) (Y ∪ (U ∪ V))).card + T.card) ≤
        8*D.mass.card + 4*t*m + 8*poolSize d l t m := by
  by_cases h : T.card ≤ (D.readyLabels q (X ∪ (S ∪ T)) (Y ∪ (U ∪ V))).card
  · obtain ⟨F',B',π',G,hg,h₁,h₂,h₃⟩ := renew a hr hc hl hm hj ht hd hs
    refine ⟨_,_,_,G,hg,h₁,?_,?_⟩
    · linarith only [h₁,h₂,Nat.zero_le (t*m),Nat.zero_le (poolSize d l t m)]
    linarith only [h,h₃]
  obtain ⟨E,h₁,h₂,h₃,h₄,h₅,h₆,h₇,f,hf,hinj⟩ :=
    b.install a.standard a.aligned hb hr.bound hp hK
  have ha : Available E B l (r+1) K J :=
    ⟨a.lift,a.stock,a.points,h₅.trans a.active,h₁,h₂,h₄,h₃,a.pos⟩
  have hmult (L) (hL : L ⊆ T) : L.card ≤ 1*(L.image f).card := by
    rw [card_image_of_injOn (hinj.mono hL),one_mul]
  obtain ⟨F',B',π',G,hg,h₈,h₉,h₁₀⟩ := renew_routes ha hf hmult hc hl hm hj ht hd hs
  refine ⟨_,_,_,G,hg,by omega,?_,?_⟩
  · linarith only [h₆,h₇,h₉,h₁₀]
  linarith only [h,h₇,h₈,Nat.zero_le T.card,Nat.zero_le (t*m),Nat.zero_le (poolSize d l t m)]

end QGCT.Quantum.Residual.Branch
