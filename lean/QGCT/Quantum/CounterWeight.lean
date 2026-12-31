module

public import QGCT.Quantum.CounterSupport

/-!
# An exact count of enabled data positions
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token QGCT.Quantum.Token.Node

variable {m : ℕ} {I P : Type} {X Y : I → P → Bool}
    {σ τ : Perm P} {u v : Node I P}

open scoped Classical

variable [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
lemma inPair_inj : Function.Injective (inPair (I:=I) (P:=P)) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  simp [inPair] at h
  exact Prod.ext h.2 h.1

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
lemma outPair_inj : Function.Injective (outPair (I:=I) (P:=P)) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  simp [outPair] at h
  exact Prod.ext h.1 h.2

lemma support_card (X Y : I → P → Bool) :
    (support X Y).card = (fixed I P).card + (enabled X).card + (enabled Y).card := by
  have ha : Disjoint (fixed I P) ((enabled X).image inPair) := by
    apply disjoint_left.mpr
    rintro _ h hv
    obtain ⟨⟨i,p⟩,_,rfl⟩ := mem_image.mp hv
    have he : Arc (1 : Perm P) blank blank (port p) (c i) := (mem_filter.mp h).2
    cases he with
    | incoming _ _ hx => cases hx
  have hb : Disjoint (fixed I P ∪ (enabled X).image inPair) ((enabled Y).image outPair) := by
    apply disjoint_left.mpr
    rintro _ h hv
    obtain ⟨⟨i,p⟩,_,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp h with h|h
    · have he : Arc (1 : Perm P) blank blank (d i) (port p) := (mem_filter.mp h).2
      cases he with
      | outgoing _ _ hx => cases hx
    obtain ⟨⟨j,q⟩,_,he⟩ := mem_image.mp h
    simp [inPair,outPair] at he
  rw [decomposition,card_union_of_disjoint hb,card_union_of_disjoint ha,
    card_image_of_injective _ inPair_inj,card_image_of_injective _ outPair_inj]

def digitsAt (X Y : I → P → Bool) (j : I × P) :=
  (X j.1 j.2).toNat + (Y j.1 j.2).toNat

omit [DecidableEq I] [DecidableEq P] in
lemma enabled_card (X : I → P → Bool) :
    (enabled X).card = ∑ j : I × P, (X j.1 j.2).toNat := by
  rw [enabled,card_filter]
  exact sum_congr rfl fun j _ => by cases X j.1 j.2 <;> simp

theorem table_count (g : Node I P ≃ Fin m) (σ : Perm P) (X Y : I → P → Bool) :
    count (matrix g σ X Y) = (fixed I P).card + ∑ j, digitsAt X Y j := by
  have he : rawCount X Y = (support X Y).card := by rw [support,card_filter];rfl
  rw [weight_eq,he,support_card,enabled_card,enabled_card,add_assoc,←sum_add_distrib]
  rfl

end QGCT.Quantum.Counter
