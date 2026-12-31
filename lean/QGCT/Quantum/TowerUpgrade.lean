module

public import QGCT.Quantum.TowerSend

/-!
# Pricing the revised marker set and the omitted labels
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m k t l P : ℕ} {C : Circuit signature (m*m) 1}
    {i j : Fin (m*m)} {L S T X : Finset (Fin (m*m))} {g h : Fin C.size}
    {H F : Finset (Fin m)} {x : BitString (m*m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size}

open scoped Classical

variable {D : Frame C (allowed F) π}

lemma Routes.price (a : D.Routes k f S) :
    S.card ≤ 4*(S.image f).card := by
  refine (card_le_card ?_).trans (D.near_card (S.image f))
  exact fun _ h => (a _ h).some.near (mem_image_of_mem _ h)

theorem Routes.divide (a : D.Routes k f S) (r : ℕ) (hr : 4*r ≤ S.card) :
    ∃ T L : Finset (Fin (m*m)), T ⊆ S ∧ L ⊆ S ∧ r ≤ L.card ∧
      S.card ≤ T.card + 4*r ∧ ∀ i ∈ T, ∀ j ∈ L, f i < f j := by
  have := a.price
  let U := S.image f
  obtain ⟨V,hV,hv,hp⟩ := Bridge.ordered_cut U Fin.val
    (fun _ _ _ _ h => Fin.ext h) (U.card-r) (Nat.sub_le _ _)
  let T := S.filter fun i => f i ∈ V
  let L := S \ T
  have he : L.image f = U \ V := by
    ext g
    constructor
    · intro hg
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ hi,fun e => hn (mem_filter.mpr ⟨hi,e⟩)⟩
    intro h
    obtain ⟨hg,hn⟩ := mem_sdiff.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hi,fun e => hn (mem_filter.mp e).2⟩,rfl⟩
  have hs : L ⊆ S := sdiff_subset
  have hc : (L.image f).card = r := by
    rw [he,card_sdiff_of_subset hV,hv]
    unfold U
    omega
  have hT : T ⊆ S := filter_subset _ _
  have hl : D.Routes k f L := fun _ h => a _ (hs h)
  refine ⟨T,L,hT,hs,?_,?_,?_⟩
  · exact hc.ge.trans card_image_le
  · have := hl.price
    have hj : L.card + T.card = S.card := card_sdiff_add_card_eq_card hT
    omega
  exact fun i hi j hj => hp _ (mem_filter.mp hi).2 _ (he ▸ mem_image_of_mem f hj)

theorem upgrade_weighted {ρ : ℕ}
    (hmult : ∀ U ⊆ T, U.card ≤ ρ*(U.image f).card) (R : Marks F l) (hH : H.card ≤ t) (hm : 1 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : D.standard) (ha : D.aligned) (hp : D.Bound P) (hk : D.bounded P)
    (hs : D.active ⊆ arcInputs m) (hL : D.Routes k f L) (hT : D.Routes k f T)
    (ht : ∀ i ∈ T, ∀ j ∈ L, f i < f j) :
    ∃ G : Frame C (allowed (F \ R.pool)) (Added π H R L D.pathLocks D.z),
      G.active ⊆ eligible H ∧ G.standard ∧ G.aligned ∧
      G.Bound (allowanceFor k P t) ∧ G.bounded (allowanceFor k P t) ∧
      G.mass.card ≤ D.mass.card ∧ D.active.card ≤ G.active.card + 2*t*m ∧
      ρ*G.mass.card + T.card ≤ ρ*D.mass.card + 2*t*m := by
  let V := T ∩ eligible H
  have hV : D.Routes k f V := fun _ h => hT _ (mem_inter.mp h).1
  let G := V.image f
  have he (g) (hg : g ∈ G) : ∃ i ∈ V, f i = g := mem_image.mp hg
  let _ : Nonempty (Fin (m*m)) := ⟨⟨0,Nat.mul_pos hm hm⟩⟩
  choose! source hs' hf using he
  have route (g) (hg : g ∈ G) : Nonempty (D.Port k (source g) g) := by
    have hh := hV _ (hs' g hg)
    rw [hf g hg] at hh
    exact hh
  let wire := fun g => if hg : g ∈ G then (route g hg).some.wire else .input (source g)
  let cost := fun g => D.chargesFor H R (source g)
  let a : D.Release (allowed (F \ R.pool)) (D.active ∩ eligible H)
      (Added π H R L D.pathLocks D.z) G (allowanceFor k P t) := {
    chosen := fun g hg => D.binary_mass ((route g hg).some.binary_mem)
    reserve := reserve_expand R
    keep := inter_subset_left
    smaller := fun _ h => h.1
    port := fun g => .pass (.lit (wire g) true)
    pins := cost
    operand := by
      intro g hg
      refine ⟨.relay _,singleton_subset_iff.mpr ?_⟩
      rw [show wire g = _ from dite_eq_left hg]
      exact (mem_filter.mp (route g hg).some.binary.left).2
    free := fun _ _ => charge_clear R H _
    aligned := fun _ _ => charge_sub ha R H _
    bound := fun _ h => charge_bound (route _ h).some R hp hH
    valid := by
      intro g hg x hx hy
      obtain ⟨hh,hu⟩ := mem_inter.mp (hs' g hg)
      rw [show wire g = _ from dite_eq_left hg]
      exact (route _ hg).some.send R hc hu (fun e => (ht _ hh _ e).ne rfl)
        hL (fun _ h => (hf _ hg) ▸ ht _ hh _ h) hx hy }
  have hu : P ≤ allowanceFor k P t := by unfold allowanceFor;omega
  refine ⟨a.updated,inter_subset_right,a.standard ho,a.contexts ha,a.cost (fun g =>
    (hp g).trans hu),fun g => (hk g).trans hu,(Nat.le_add_right _ _).trans a.gain,?_,?_⟩
  · exact (loss hs H).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hH)) _)
  have h₁ : T.card ≤ V.card + 2*t*m :=
    (loss (hT.sub.trans hs) H).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hH)) _)
  have h₂ : V.card ≤ ρ*G.card := hmult V inter_subset_left
  linarith only [h₁,h₂,Nat.mul_le_mul_left ρ a.gain]

theorem upgrade (R : Marks F l) (hH : H.card ≤ t) (hm : 1 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : D.standard) (ha : D.aligned) (hp : D.Bound P) (hk : D.bounded P)
    (hs : D.active ⊆ arcInputs m) (hL : D.Routes k f L) (hT : D.Routes k f T)
    (ht : ∀ i ∈ T, ∀ j ∈ L, f i < f j) :
    ∃ G : Frame C (allowed (F \ R.pool)) (Added π H R L D.pathLocks D.z),
      G.active ⊆ eligible H ∧ G.standard ∧ G.aligned ∧
      G.Bound (allowanceFor k P t) ∧ G.bounded (allowanceFor k P t) ∧
      G.mass.card ≤ D.mass.card ∧ D.active.card ≤ G.active.card + 2*t*m ∧
      4*G.mass.card + T.card ≤ 4*D.mass.card + 2*t*m := by
  apply upgrade_weighted _ R hH hm hc ho ha hp hk hs hL hT ht
  intro U hU
  have hu : D.Routes k f U := fun _ h => hT _ (hU h)
  exact hu.price

end QGCT.Quantum.Residual.Frame
