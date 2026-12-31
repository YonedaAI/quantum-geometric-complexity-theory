module

public import QGCT.Quantum.TideReserve

/-!
# Renewing the supply of projections after simultaneous control assignments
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

variable {m k t d K l : ℕ} {C : Circuit signature (m*m) 1} {i : Fin (m*m)}
    {L S T : Finset (Fin (m*m))} {g h : Fin C.size} {H B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size} {D : Frame C (allowed F) π}
    {r q J : ℕ}

open scoped Classical

open PairedCut

def reserveSize (d l t m : ℕ) :=
  poolSize d l t m + count (2*(Residual.size (spread d l t) t+t)) t*m

theorem renew_pairs {e : ℕ} {W : Finset (D.PairedCut q e)}
    (a : Available D B l (r+1) K J) (hf : Packed W)
    (hρ : ∀ a ∈ W, a.mate ≠ back a.pivot)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hj : J+J ≤ m)
    (he : e ≤ 9) (hq : 100 ≤ q) (ht : K + 60*(q*K) ≤ t)
    (hd : d ≤ J) (hs : Residual.size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      G.mass.card + 4*D.active.card ≤ D.mass.card + 4*G.active.card + 8*t*m ∧
      G.mass.card + W.card ≤ D.mass.card + 2*t*m + reserveSize d l t m := by
  have hk : K ≤ budget q K t := by unfold budget;omega
  let N := reserveSize d l t m
  by_cases hw : W.card ≤ N
  · have h₁ := a.stock
    rw [Nat.succ_mul] at h₁
    refine ⟨F,B,π,D,⟨fun E h => a.lift _ (h.trans hd),by omega,a.points.trans hk,a.active,
      a.standard,a.aligned,fun g => (a.bound g).trans hk,
      fun g => (a.bounded g).trans hk,a.pos.trans hk⟩,le_rfl,Nat.le_add_right _ _,?_⟩
    change _+W.card ≤ _+N
    omega
  obtain ⟨T,L,hT,hL,_,hN,hsize,hh⟩ := hf.divide N (by omega)
  have p := hf.mono hL
  obtain ⟨μ,M,prep⟩ := p.prepare
  have h₃ : count (2*(Residual.size (spread d l t) t+t)) t*m < (pivots L).card := by
    rw [hN]
    unfold N reserveSize poolSize
    omega
  obtain ⟨R,hR⟩ := Marks.choose hl a.stock
  obtain ⟨H,hu,hv⟩ := prep.reserve p (fun _ h => hρ _ (hL h))
    a.lift a.bound a.aligned a.points (a.active.trans (eligible_sub _)) R he hq a.pos ht hs hj h₃
  have hH : H.card ≤ t := by omega
  obtain ⟨G,hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hf.settle hT hL prep hh R hu hc a.standard
    a.aligned a.bound a.bounded (a.active.trans (eligible_sub _)) he hq a.pos ht
  refine ⟨_,H,_,G,⟨hv,hR,hH.trans (by unfold budget;omega),hg,h₁,h₂,h₃,h₄,
    a.pos.trans hk⟩,h₅,h₆,?_⟩
  change _+W.card ≤ _+N
  omega

end QGCT.Quantum.Residual.Tide
