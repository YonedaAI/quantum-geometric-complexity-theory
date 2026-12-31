module

public import QGCT.Quantum.BeaconCombine

/-!
# One gate for every early single reader

An ordered cut reserves only Oₖ(m) late address labels. Every earlier
single reader outside the paid gates transmits its input whenever its
own two flags are enabled on the common promise.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Beacon

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Promised
open QGCT.Quantum.Localize QGCT.Quantum.Frontier

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {S : Finset (Fin (m*m))}


def late (k m : ℕ) := 2*(reserveCount k+1)*m+1

private lemma reserve (R : Readers C S) (hi : Function.Injective R.marker)
    (hS : S ⊆ arcInputs m) (hs : late k m < S.card) :
    ∃ W ⊆ S, S.card = W.card + late k m ∧
      ∃ L ⊆ S, Bridge.Early R W L ∧ Bridge.Room ∅ L (reserveCount k) := by
  open Bridge in
    have hinj : Set.InjOn (filteredGate R) ↑S := by
      intro i hi' j hj' he
      change i ∈ S at hi'
      change j ∈ S at hj'
      rw [filteredGate_in _ _ hi',filteredGate_in _ _ hj'] at he
      exact congrArg Subtype.val (hi (Fin.ext he))
  obtain ⟨W,hw,he,ht⟩ := Bridge.ordered_cut S (Bridge.filteredGate R) hinj
    (S.card-late k m) (Nat.sub_le _ _)
  have hl := card_sdiff_add_card_eq_card hw
  refine ⟨W,hw,by omega,S \ W,sdiff_subset,ht,
    Bridge.Room.of_count (sdiff_subset.trans hS) ?_⟩
  rw [card_empty,zero_add]
  have := Nat.mul_le_mul_right m (show 2*reserveCount k ≤ 2*(reserveCount k+1) by omega)
  unfold late at *
  omega

theorem simultaneous (h : Pack A) (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hs : S ⊆ Bridge.singles C) (ha : ∀ i ∈ S, ∀ g, Reads C i g → Available A g) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+S.card) ≤
      (k+55512)*C.size+196*(m*(m-1))+k*late k m := by
  classical
  by_cases hd : late k m < S.card
  · have hS : S ⊆ arcInputs m := hs.trans (filter_subset _ _)
    have hsize : 1 < S.card := lt_of_le_of_lt (by unfold late;omega) hd
    have hr : Resilient (directedHamiltonian m) S 1 :=
      fun i hi => hamiltonian_resilient (by omega) i (hS hi)
    obtain ⟨o,ho⟩ := Unbranched.output_gate hc hr hsize
    obtain ⟨R⟩ := readers_exist hc hr hsize (fun _ hi => (mem_filter.mp (hs hi)).2)
    have hi := R.marker_injective hc hr hsize
    obtain ⟨W,hW,hw,L,hL,ht,hl⟩ := reserve R hi hS hd
    let gate (i : ↥W) := R.marker ⟨i.val,hW i.property⟩
    have hinj : Function.Injective gate :=
      fun _ _ he => Subtype.ext (congrArg (Subtype.val : ↥S → Fin (m*m)) (hi he))
    have hav (i : ↥W) : Available A (gate i) := by
      apply ha _ (hW i.property)
      have hh := slot_in (C:=C) (R.slot ⟨i.val,hW i.property⟩)
      rw [R.source] at hh
      exact hh
    have hb : ∀ g ∈ univ.image gate, Available A g := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      exact hav i
    have hh := Beacon.combine h hk hm hm' hc _ hb
    specialize hh (by
      intro M
      refine ⟨Enabled L M.z,rich _ (by omega) hl,?_⟩
      intro g hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      let t : ↥S := ⟨i.val,hW i.property⟩
      refine ⟨flags i.val,(flags_sub _).trans subset_union_right,
        (flags_size _).trans (by decide),i.val,?_⟩
      intro x hx he
      exact Bridge.transmits hc R t (by simp [ho])
        (binary (hav i).2) hL (ht _ i.property) x
        (Or.inr (hx _ (hS (hW i.property)) he)))
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe] at hh
    rw [hw]
    linarith only [hh]
  have hh := Beacon.combine h hk hm hm' hc ∅ (by simp)
    (fun _ => ⟨_,always hm,by simp⟩)
  rw [card_empty] at hh
  linarith only [hh,Nat.mul_le_mul_left k (le_of_not_gt hd)]

theorem clean_count (h : Pack A) (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+(clean A).card) ≤
      (k+55512)*C.size+196*(m*(m-1))+k*late k m :=
  simultaneous h hk hm hm' hc (clean_sub A) (fun _ hi _ => available hi)

end QGCT.Quantum.Beacon
