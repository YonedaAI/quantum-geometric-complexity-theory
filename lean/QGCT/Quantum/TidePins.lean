module

public import QGCT.Quantum.TideTransfer
public import QGCT.Quantum.TowerRenew

/-!
# Charging the old and new contexts of paired cuts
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
    {a b : D.PairedCut k e} {L M T : Finset (D.PairedCut k e)}

open scoped Classical

namespace PairedCut

variable {μ : Fin (m*m) → Fin (m*m)} {N : Fin (m*m) → Finset (Fin (m*m))}

def usable (H : Finset (Fin m)) (L : Finset (D.PairedCut k e)) :=
  L.filter fun a => a.labels ⊆ eligible H

lemma Packed.loss (p : Packed L) (hs : D.active ⊆ arcInputs m) (H : Finset (Fin m)) :
    L.card ≤ (usable H L).card + 2*H.card*m := by
  let U := usable H L
  let W := rawSet L
  have hw := Frame.loss ((raw_active (J:=L)).trans hs) H
  have h (a : D.PairedCut k e) (ha : a ∈ L \ U) :
      ∃ i ∈ a.labels, i ∉ eligible H := by
    by_contra! hn
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,fun _ h => hn _ h⟩)
  rcases eq_empty_or_nonempty L with he|⟨c,_⟩
  · simp [he]
  let _ : Nonempty (Fin (m*m)) := ⟨c.pivot⟩
  choose! f hf hn using h
  have h₁ : (L \ U).card ≤ (W \ eligible H).card := by
    apply card_le_card_of_injOn f
    · exact fun u hu => mem_sdiff.mpr ⟨mem_biUnion.mpr
        ⟨_,(mem_sdiff.mp hu).1,hf u hu⟩,hn _ hu⟩
    intro u hu v hv he
    by_contra ne
    exact disjoint_left.mp (p (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 ne).1 (hf _ hu)
      (he.symm ▸ hf _ hv)
  have h₂ := card_sdiff_add_card_inter W (eligible H)
  have h₃ := card_sdiff_add_card_eq_card (show U ⊆ L from filter_subset _ _)
  change W.card ≤ (W ∩ eligible H).card + _ at hw
  change L.card ≤ U.card + _
  omega

def overhead (e k K t : ℕ) := (e+2)*(k*K)+(e+3)*K+K+7+t*t

variable (a : D.PairedCut k e)

def request (R : Marks F l) (H : Finset (Fin m)) :=
  a.old ∪ a.labels.biUnion R.flags ∪ (internal H \ loops F)

lemma request_bound (R : Marks F l) (hb : D.Bound K) (hH : H.card ≤ t) :
    (a.request R H).card + 1 ≤ overhead e k K t := by
  have h := (card_union_le _ _).trans (Nat.add_le_add (card_union_le a.old
      (a.labels.biUnion R.flags)) (show (internal H \ loops F).card ≤ t*t from
    (card_le_card sdiff_subset).trans
      (card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul hH hH))))
  have h' := Scope.Masking.Anchors.union_cost (S:=a.labels) (fun i _ => R.amount i)
  have : a.labels.card ≤ 2 := card_le_two
  have := a.old_fee hb
  unfold request overhead
  omega

lemma request_allowed (R : Marks F l) (ha : D.aligned) (H : Finset (Fin m)) :
    a.request R H ⊆ allowed (F \ R.pool) := by
  refine union_subset (union_subset ((a.old_allowed ha).trans (reserve_expand R))
    (biUnion_subset.mpr ?_)) (Subset.trans (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
      (reserve_expand R))
  intro i hi j hj
  obtain ⟨u,_,rfl⟩ := mem_image.mp hj
  exact mem_compl.mpr (by simp [off_loop,R.mem])

lemma request_clear (R : Marks F l) (H : Finset (Fin m)) (hs : D.active ⊆ arcInputs m) :
    Disjoint (a.request R H) (D.active ∩ eligible H) := by
  refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨a.old_free.mono_right inter_subset_left,?_⟩,?_⟩
  · exact loop_free.mono (biUnion_subset.mpr fun _ _ => R.owned _)
      (inter_subset_left.trans hs)
  apply disjoint_left.mpr
  intro j hj hh
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact (mem_compl.mp (internal_iff.mp (mem_inter.mp (mem_inter.mp hh).2).2).1)
    (internal_iff.mp (mem_sdiff.mp hj).1).1

end PairedCut

end QGCT.Quantum.Residual.Frame
