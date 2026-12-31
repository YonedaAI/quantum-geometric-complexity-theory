module

public import QGCT.Quantum.SpireRelease
public import QGCT.Quantum.TowerRenew

/-!
# Preserving the smaller Hamiltonicity tests during merge removal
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

variable {m k t d K l : ℕ} {C : Circuit signature (m*m) 1} {i : Fin (m*m)}
    {L S T : Finset (Fin (m*m))} {g h : Fin C.size} {H B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size} {D : Frame C (allowed F) π}
    {r q J : ℕ}

open scoped Classical

private lemma count_mono (k : ℕ) (hk : 1 ≤ k) : Monotone (count k) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [count]
  exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_left _ _)

theorem renew_returns
    (a : Available D B l (r+1) K J)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hj : J+J ≤ m)
    (ht : K + 6*(q*K) + 6*K ≤ t)
    (hd : d ≤ J) (hs : size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      D.active.card ≤ G.active.card + 2*t*m ∧
      12*G.mass.card + (D.blocked q).card ≤
        12*D.mass.card + 2*t*m + 12*poolSize d l t m := by
  have hk : K ≤ budget q K t := by unfold budget;omega
  let S := D.blocked q
  let N := poolSize d l t m
  by_cases he : S.card ≤ 12*N
  · have h₁ := a.stock
    rw [Nat.succ_mul] at h₁
    refine ⟨F,B,π,D,⟨fun E h => a.lift _ (h.trans hd),by omega,a.points.trans hk,a.active,
      a.standard,a.aligned,fun g => (a.bound g).trans hk,
      fun g => (a.bounded g).trans hk,a.pos.trans hk⟩,le_rfl,Nat.le_add_right _ _,?_⟩
    change 12*_+S.card ≤ _+12*N
    omega
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! f hf' using (fun i hi => (mem_filter.mp (show i ∈ S from hi)).2)
  have hf : D.Pulses q f S := hf'
  obtain ⟨T,L,hT,hL,hN,hsize,hh⟩ := hf.divide N (by omega)
  have h₁ : D.Pulses q f T := fun _ h => hf _ (hT h)
  have h₂ : D.Pulses q f L := fun _ h => hf _ (hL h)
  have h₃ : L ⊆ arcInputs m := (h₂.sub.trans a.active).trans (eligible_sub _)
  have h₄ (i) (hi : i ∈ L) : (vertices (D.rails i)).card ≤ 2*(3*(q*K)) :=
    (vertices_card _).trans (Nat.mul_le_mul_left _ ((h₂ _ hi).some.fee a.bound))
  have h₅ : count (size (spread d l t) t) (2*(3*(q*K)))*m < L.card := by
    have hpos : 1 ≤ size (spread d l t) t := by unfold size width;omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m (count_mono _ hpos (by omega)))
      (show count (size (spread d l t) t) t*m < L.card from hN)
  obtain ⟨Z,hZ,ho⟩ := supply h₃ h₄ h₅
  let H := B ∪ Z
  have hH : H.card ≤ t := (card_union_le _ _).trans
    ((Nat.add_le_add a.points hZ).trans (by omega))
  obtain ⟨R,hR⟩ := Marks.choose hl a.stock
  have hv : Lift (Added π H R L D.rails D.z) H (F \ R.pool) d :=
    a.lift.extend R subset_union_left hH (fun _ e => (h₄ _ e).trans (by omega))
      (fun _ h e => disjoint_left.mp (D.rails_free _) e (h₂.sub h))
      (fun _ _ => disjoint_left.mpr fun _ h => mem_compl.mp (rails_allowed a.aligned _ h))
      (Offers.weaken ho B) hs hj _
  obtain ⟨G,hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := release_returns R hH hm hc a.standard a.aligned a.bound
    a.bounded (a.active.trans (eligible_sub _)) h₂ h₁ hh
  have hu : returnBound q K t ≤ budget q K t := by
    unfold returnBound budget allowanceFor
    omega
  refine ⟨_,H,_,G,⟨hv,hR,hH.trans (by unfold budget;omega),hg,h₁,h₂,fun g =>
    (h₃ g).trans hu,fun g => (h₄ g).trans hu,a.pos.trans hk⟩,h₅,h₆,?_⟩
  change 12*_+S.card ≤ _+12*N
  omega

end QGCT.Quantum.Residual.Spire
