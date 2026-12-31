module

public import QGCT.Quantum.RidgeSend

/-!
# One payment per pair outside the two endpoint losses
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

variable {m k t l P : ℕ} {C : Circuit signature (m*m) 1}
    {i j : Fin (m*m)} {L S X T : Finset (Fin (m*m))} {g h : Fin C.size}
    {H F : Finset (Fin m)} {x y : BitString (m*m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size}

open scoped Classical

variable {D : Frame C (allowed F) π}

variable {e : ℕ} {μ : Fin (m*m) → Fin (m*m)}

namespace Interlocks

theorem divide (a : D.Interlocks k e μ f S) (r : ℕ) (hr : r ≤ S.card) :
    ∃ T L : Finset (Fin (m*m)), T ⊆ S ∧ L ⊆ S ∧ r ≤ L.card ∧
      S.card ≤ T.card + r ∧ ∀ i ∈ T, ∀ j ∈ L, f i < f j := by
  obtain ⟨T,ht,hv,h⟩ := Bridge.ordered_cut S (fun i => (f i).val)
    (fun _ hi _ hj e => a.gate hi hj (Fin.ext e)) (S.card-r) (Nat.sub_le _ _)
  have := card_sdiff_add_card_eq_card ht
  exact ⟨T,S \ T,ht,sdiff_subset,by omega,by omega,h⟩

lemma eligible_loss (a : D.Interlocks k e μ f T)
    (hs : D.active ⊆ arcInputs m) (hH : H.card ≤ t) :
    T.card ≤ ((T ∩ eligible H).filter fun i => μ i ∈ eligible H).card + 4*t*m := by
  let V := T ∩ eligible H
  let Q := V.filter fun i => μ i ∈ eligible H
  have h₁ := loss (a.sub.trans hs) H
  have h₂ := loss ((a.mono (show V ⊆ T from inter_subset_left)).second.trans hs) H
  have h₃ : (V.image μ ∩ eligible H).card ≤ Q.card := by
    apply le_trans _ (card_image_le (f:=μ) (s:=Q))
    apply card_le_card
    intro j hj
    obtain ⟨hi,hh⟩ := mem_inter.mp hj
    obtain ⟨i,hv,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hv,hh⟩,rfl⟩
  rw [card_image_of_injOn (a.mono (show V ⊆ T from inter_subset_left)).label] at h₂
  have := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hH)
  change T.card ≤ V.card + _ at h₁
  change T.card ≤ Q.card + 4*t*m
  rw [show 4*t*m = 2*t*m+2*t*m by ring]
  omega

end Interlocks

theorem release_interlocks (R : Marks F l) (hH : H.card ≤ t) (hm : 1 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : D.standard) (ha : D.aligned) (hp : D.Bound P) (hk : D.bounded P)
    (hs : D.active ⊆ arcInputs m) (hL : D.Interlocks k e μ f L)
    (hT : D.Interlocks k e μ f T) (ht : ∀ i ∈ T, ∀ j ∈ L, f i < f j) :
    ∃ G : Frame C (allowed (F \ R.pool)) (Projected π H R L D.locks D.z),
      G.active ⊆ eligible H ∧ G.standard ∧ G.aligned ∧
      G.Bound (interlockBound k e P t) ∧ G.bounded (interlockBound k e P t) ∧
      G.mass.card ≤ D.mass.card ∧ D.active.card ≤ G.active.card + 2*t*m ∧
      G.mass.card + T.card ≤ D.mass.card + 4*t*m := by
  let V := (T ∩ eligible H).filter fun i => μ i ∈ eligible H
  have hV : D.Interlocks k e μ f V := hT.mono ((filter_subset _ _).trans inter_subset_left)
  let G := V.image f
  have he (g) (hg : g ∈ G) : ∃ i ∈ V, f i = g := mem_image.mp hg
  let _ : Nonempty (Fin (m*m)) := ⟨⟨0,Nat.mul_pos hm hm⟩⟩
  choose! source hs' hf using he
  have route (g) (hg : g ∈ G) : Nonempty (D.Interlock k e (source g) (μ (source g)) g) := by
    have hh := hV.witness _ (hs' g hg)
    rw [hf g hg] at hh
    exact hh
  let bit := fun g => if hg : g ∈ G then !(route g hg).some.control else false
  let cost := fun g => if hg : g ∈ G then (route g hg).some.charges H R else ∅
  let a : D.Release (allowed (F \ R.pool)) (D.active ∩ eligible H)
      (Projected π H R L D.locks D.z) G (interlockBound k e P t) := {
    chosen := fun g hg => (route g hg).some.paid
    reserve := reserve_expand R
    keep := inter_subset_left
    smaller := fun _ h => h.1
    port := fun g => .pass (.fixed (bit g))
    pins := cost
    operand := fun _ _ => ⟨.fixed _,empty_subset _⟩
    free := by
      intro g h
      rw [show cost g = _ from dite_eq_left h]
      exact (route _ h).some.charge_clear R H
    aligned := by
      intro g h
      rw [show cost g = _ from dite_eq_left h]
      exact (route _ h).some.charge_sub ha R H
    bound := by
      intro g h
      rw [show cost g = _ from dite_eq_left h]
      exact (route _ h).some.charge_bound R hp hH
    valid := by
      intro g hg x hx hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp (hs' g hg)
      obtain ⟨hh,hu⟩ := mem_inter.mp h₁
      rw [show bit g = _ from dite_eq_left hg]
      rw [show cost g = _ from dite_eq_left hg] at hy
      exact (route _ hg).some.send R hc hu h₂
        hL (fun _ h => (hf _ hg) ▸ ht _ hh _ h) hx hy }
  have hu : P ≤ interlockBound k e P t := by unfold interlockBound;omega
  refine ⟨a.updated,inter_subset_right,a.standard ho,a.contexts ha,a.cost (fun g =>
    (hp g).trans hu),fun g => (hk g).trans hu,(Nat.le_add_right _ _).trans a.gain,?_,?_⟩
  · exact (loss hs H).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hH)) _)
  have h₁ : T.card ≤ V.card + 4*t*m := hT.eligible_loss hs hH
  have h₂ : G.card = V.card := card_image_of_injOn hV.gate
  have := a.gain
  omega

end QGCT.Quantum.Residual.Frame
