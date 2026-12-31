module

public import QGCT.Quantum.CrestSend

/-!
# Collecting primary and secondary savings from surviving labels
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

variable {s : Fin (m*m) → Fin C.size}

theorem Passes.redeem (hT : D.Passes k P f s T)
    (R : Marks F l) (hH : H.card ≤ t)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ha : D.aligned) (hp : D.Bound P)
    (hL : D.Routes k f L) (ht : ∀ i ∈ T, ∀ j ∈ L, f i < f j)
    (hg : g ∈ cover (T ∩ eligible H) f s) :
    ∃ u : Form (Wire (m*m) C.size), ∃ U : Finset (Fin (m*m)),
      g ∈ D.mass ∧ (Light u ∧ u.deps ⊆ (D.form g).deps) ∧
      Disjoint U (D.active ∩ eligible H) ∧ U ⊆ allowed (F \ R.pool) ∧
      U.card ≤ allowanceFor k P t + P ∧
      ∀ x, Added π H R L D.pathLocks D.z x → Fixed x D.z U →
        sig C g x = u.eval (traceAt C x) := by
  obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hg
  obtain ⟨hi,he⟩ := mem_inter.mp hi
  obtain ⟨a,hne,ha'⟩ := hT _ hi
  have hu := charge_bound a R hp hH
  by_cases h : g = f i
  · subst g
    refine ⟨.pass (.lit a.wire true),D.chargesFor H R i,D.binary_mass a.binary_mem,
      ⟨.relay _,singleton_subset_iff.mpr (mem_filter.mp a.binary.left).2⟩,charge_clear R H i,
      charge_sub ha R H i,hu.trans (Nat.le_add_right _ _),?_⟩
    exact fun x hx hy => a.send R hc he (fun e => (ht _ hi _ e).ne rfl)
      hL (ht _ hi) hx hy
  have hs : g = s i := mem_singleton.mp ((mem_insert.mp hg).resolve_left h)
  subst g
  obtain ⟨hm,u,hl,hd,U,hU,hc',hv⟩ := ha'.resolve_left (Ne.symm h)
  refine ⟨u,D.chargesFor H R i ∪ U,hm,⟨hl,hd⟩,disjoint_union_left.mpr
    ⟨charge_clear R H i,disjoint_left.mpr fun _ hu hh =>
      (mem_sdiff.mp (hU hu)).2 (mem_inter.mp hh).1⟩,union_subset (charge_sub ha R H i)
      ((hU.trans sdiff_subset).trans (reserve_expand R)),
    (card_union_le _ _).trans (Nat.add_le_add hu hc'),?_⟩
  exact fun x hx hy => (hv _ hx.1 (fun _ h => hy _ (mem_union_right _ h))
    (a.send_partner hne R hc he hL (ht _ hi) hx (fun _ h => hy _ (mem_union_left _ h)))).symm

theorem Passes.upgrade (hT : D.Passes k P f s T)
    (R : Marks F l) (hH : H.card ≤ t)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : D.standard) (ha : D.aligned) (hp : D.Bound P) (hk : D.bounded P)
    (hs : D.active ⊆ arcInputs m) (hL : D.Routes k f L)
    (ht : ∀ i ∈ T, ∀ j ∈ L, f i < f j) :
    ∃ G : Frame C (allowed (F \ R.pool)) (Added π H R L D.pathLocks D.z),
      G.active ⊆ eligible H ∧ G.standard ∧ G.aligned ∧
      G.Bound (allowanceFor k P t + P) ∧ G.bounded (allowanceFor k P t + P) ∧
      G.mass.card ≤ D.mass.card ∧ D.active.card ≤ G.active.card + 2*t*m ∧
      G.mass.card + (cover T f s).card ≤ D.mass.card + 4*t*m := by
  let V := T ∩ eligible H
  let G := cover V f s
  let _ : Nonempty (Form (Wire (m*m) C.size)) := ⟨.pass (.fixed false)⟩
  choose! port pins hm hd hf hs' hb hv using
    (show ∀ g ∈ G, _ from fun g hg => hT.redeem R hH hc ha hp hL ht hg)
  let a : D.Release (allowed (F \ R.pool)) (D.active ∩ eligible H)
      (Added π H R L D.pathLocks D.z) G (allowanceFor k P t + P) := {
    chosen := fun _ h => hm _ h
    reserve := reserve_expand R
    keep := inter_subset_left
    smaller := fun _ h => h.1
    port := port
    pins := pins
    operand := hd
    free := hf
    aligned := hs'
    bound := hb
    valid := hv }
  have hu : P ≤ allowanceFor k P t + P := Nat.le_add_left _ _
  refine ⟨a.updated,inter_subset_right,a.standard ho,a.contexts ha,a.cost (fun g =>
    (hp g).trans hu),fun g => (hk g).trans hu,(Nat.le_add_right _ _).trans a.gain,?_,?_⟩
  · exact (loss hs H).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hH)) _)
  have h₁ : T.card ≤ V.card + 2*t*m :=
    (loss (hT.routes.sub.trans hs) H).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hH)) _)
  have h₂ : (cover T f s).card ≤ G.card + 2*(T.card-V.card) :=
    cover_loss inter_subset_left
  have h₃ := a.gain
  linarith only [h₂,h₃,Nat.sub_le_iff_le_add.mpr (show T.card ≤ 2*t*m+V.card by omega)]

end QGCT.Quantum.Residual.Frame
