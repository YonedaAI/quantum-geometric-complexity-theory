module

public import QGCT.Quantum.ContourSettle
public import QGCT.Quantum.TowerRenew

/-!
# Renewing all projection tests after a simultaneous trial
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

variable {m k t d K l : ℕ} {C : Circuit signature (m*m) 1} {i : Fin (m*m)}
    {L S T : Finset (Fin (m*m))} {g h : Fin C.size} {H B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size} {D : Frame C (allowed F) π}
    {r q J : ℕ}

open scoped Classical

open Trial

private lemma count_mono (k : ℕ) (hk : 1 ≤ k) : Monotone (count k) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [count]
  exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_left _ _)

theorem renew_trials {e : ℕ} {W : Finset (D.Trial q K e)}
    (a : Available D B l (r+1) K J) (hf : Packed W)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hj : J+J ≤ m)
    (he : e ≤ 100) (hq : 100 ≤ q) (ht : K + 6*(q*K) ≤ t)
    (hd : d ≤ J) (hs : size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      G.mass.card + 4*D.active.card ≤ D.mass.card + 4*G.active.card + 8*t*m ∧
      G.mass.card + W.card ≤ D.mass.card + 2*t*m + poolSize d l t m := by
  have hk : K ≤ budget q K t := by unfold budget;omega
  let N := poolSize d l t m
  by_cases hw : W.card ≤ N
  · have h₁ := a.stock
    rw [Nat.succ_mul] at h₁
    refine ⟨F,B,π,D,⟨fun E h => a.lift _ (h.trans hd),by omega,a.points.trans hk,a.active,
      a.standard,a.aligned,fun g => (a.bound g).trans hk,
      fun g => (a.bounded g).trans hk,a.pos.trans hk⟩,le_rfl,Nat.le_add_right _ _,?_⟩
    change _+W.card ≤ _+N
    omega
  obtain ⟨T,L,hT,hL,hn,hN,hsize,hh⟩ := hf.divide N (by omega)
  have h₃ : keys L ⊆ arcInputs m := ((keys_sub L).trans a.active).trans (eligible_sub _)
  have h₄ (i) (hi : i ∈ keys L) : (vertices (D.locks i)).card ≤ 2*(q*K) := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    exact (vertices_card _).trans (Nat.mul_le_mul_left _ (D.lock_cost a.bound b.cheap))
  have h₅ : count (size (spread d l t) t) (2*(q*K))*m < (keys L).card := by
    have hpos : 1 ≤ size (spread d l t) t := by unfold size width;omega
    rw [hN]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m (count_mono _ hpos (by omega)))
      (Nat.lt_succ_self _)
  obtain ⟨Z,hZ,ho⟩ := supply h₃ h₄ h₅
  let H := B ∪ Z
  have hu : H.card ≤ K+2*(q*K) := (card_union_le _ _).trans (Nat.add_le_add a.points hZ)
  have hH : H.card ≤ t := by omega
  obtain ⟨R,hR⟩ := Marks.choose hl a.stock
  have hv : Lift (Projected π H R (keys L) D.locks D.z) H (F \ R.pool) d :=
    a.lift.refine R subset_union_left hH (fun _ e => (h₄ _ e).trans (by omega))
      (fun _ h e => disjoint_left.mp (D.locked_free _) e (keys_sub _ h))
      (fun _ _ => disjoint_left.mpr fun _ h => by
        obtain ⟨g,_,hg⟩ := mem_biUnion.mp h
        exact mem_compl.mp (a.aligned _ hg))
      (Offers.weaken ho B) hs hj _
  obtain ⟨G,hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hf.settle hT hL hn hh R hu hc a.standard
    a.aligned a.bound a.bounded (a.active.trans (eligible_sub _)) he hq a.pos ht
  refine ⟨_,H,_,G,⟨hv,hR,hH.trans (by unfold budget;omega),hg,h₁,h₂,h₃,h₄,
    a.pos.trans hk⟩,h₅,h₆,?_⟩
  change _+W.card ≤ _+N
  omega

end QGCT.Quantum.Residual.Contour
