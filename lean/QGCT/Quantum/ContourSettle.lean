module

public import QGCT.Quantum.ContourRelease

/-!
# Net gate and active-label estimates for projection trials
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m K k e t l : ℕ} {C : Circuit signature (m*m) 1}
    {π : BitString (m*m) → Prop} {i j : Fin (m*m)} {x y z : BitString (m*m)}
    {H F : Finset (Fin m)} {D : Frame C (allowed F) π} {g h q : Fin C.size}
    {a b : D.Trial k K e} {L M T : Finset (D.Trial k K e)}

open scoped Classical

namespace Trial

lemma allowance (he : e ≤ 100) (hk : 100 ≤ k) (hK : 2 ≤ K)
    (ht : K+6*(k*K) ≤ t) : overhead e k K (K+2*(k*K)) ≤ budget k K t := by
  have h : 200 ≤ k*K := (Nat.mul_le_mul hk hK)
  have h₁ : K+2*(k*K)+300 ≤ t := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.mul_le_mul_right (k*K) he
  have h₄ := Nat.mul_le_mul_right K he
  unfold overhead budget allowanceFor pathBudget
  linarith only [h₂,h₃,h₄,he,Nat.zero_le t,Nat.zero_le K,Nat.zero_le (k*K)]

theorem Packed.settle (p : Packed M) (hT : T ⊆ M) (hL : L ⊆ M)
    (hd : Disjoint T L)
    (ht : ∀ a ∈ T, ∀ b ∈ L, a.stamp < b.stamp)
    (R : Marks F l) (hH : H.card ≤ K+2*(k*K))
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : D.standard) (ha : D.aligned) (hb : D.Bound K) (hx : D.bounded K)
    (hs : D.active ⊆ arcInputs m)
    (he : e ≤ 100) (hk : 100 ≤ k) (hK : 2 ≤ K) (h : K+6*(k*K) ≤ t) :
    ∃ G : Frame C (allowed (F \ R.pool)) (Projected π H R (keys L) D.locks D.z),
      G.active ⊆ eligible H ∧ G.standard ∧ G.aligned ∧
      G.Bound (budget k K t) ∧ G.bounded (budget k K t) ∧
      G.mass.card ≤ D.mass.card ∧
      G.mass.card + 4*D.active.card ≤ D.mass.card + 4*G.active.card + 8*t*m ∧
      G.mass.card + T.card ≤ D.mass.card + 2*t*m := by
  let W := usable H T
  have hW : W ⊆ T := filter_subset _ _
  have hw := p.mono (hW.trans hT)
  have hn (a) (ha : a ∈ W) : Disjoint a.labels (keys L) := by
    apply disjoint_left.mpr
    intro j hj hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    have ne : a ≠ b := fun h => disjoint_left.mp hd (hW ha) (h.symm ▸ hb)
    exact disjoint_left.mp (p (hT (hW ha)) (hL hb) ne).1 hj b.focus
  obtain ⟨G,hg,h₁,h₂,h₃,h₄,h₅⟩ := hw.release R hH hc ho ha hb hx hs
    (fun _ e => (mem_filter.mp e).2) hn (fun _ e => ht _ (hW e))
  have hu := allowance he hk hK h
  have h₆ := Frame.loss (sdiff_subset.trans hs : D.active \ assigned W ⊆ arcInputs m) H
  rw [← hg] at h₆
  have h₇ : T.card ≤ W.card + 2*H.card*m := (p.mono hT).loss hs H
  have h₈ := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 (show H.card ≤ t by omega))
  have h₉ := card_sdiff_add_card_eq_card ((assigned_sub W).trans (footprint_sub _))
  have h₀ : 8*t*m = 4*(2*t*m) := by ring
  have := hw.granted
  have := hw.used
  exact ⟨G,by rw [hg];exact inter_subset_right,h₁,h₂,fun g => (h₃ g).trans hu,
    fun g => (h₄ g).trans hu,by omega,by omega,by omega⟩

end Trial

end QGCT.Quantum.Residual.Frame
