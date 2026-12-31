module

public import QGCT.Quantum.SurplusCluster
public import QGCT.Quantum.LocalizeLate

/-!
# Promoting a constant fraction of arbitrary early single readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

open QGCT.BooleanSemantics QGCT.Quantum.Shield QGCT.Quantum.Bridge

variable {m d : ℕ} {C : Circuit signature (m*m) 1}
  {S : Finset (Fin (m*m))}

private lemma five {t : ℕ} (hm : 10*m ≤ 21*(t+1-2)) :
    m.choose 2 ≤ 5*t.choose 2 := by
  have hh := Nat.pow_le_pow_left hm 2
  rw [mul_pow,mul_pow] at hh
  have hd := Nat.pow_sub_le_descFactorial t 2
  have he := Nat.descFactorial_le_pow m 2
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd he
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos 2)
  linarith only [hd,he,hh,Nat.zero_le ((t+1-2)^2)]

lemma fifth (S : Finset (Fin (m*m))) (hm : 21*(d+3) ≤ m) :
    ∃ W ⊆ S, S.card ≤ 5*W.card ∧ 2*(Scope.vertices W).card+d ≤ m := by
  let t := (m-d)/2
  let V (i : Fin (m*m)) := Scope.vertices {i}
  have hv (i) : (V i).card ≤ 2 := (Scope.vertices_card _).trans (by simp)
  obtain ⟨W,hw,hc,B,hb,he⟩ := average_with S V hv
    (five (t:=t) (by unfold t;omega)) (by unfold t;omega) (by unfold t;omega)
  have hs : Scope.vertices W ⊆ B := by
    apply union_subset
    · exact image_subset_iff.mpr fun i hi => he i hi
        (mem_union_left _ (mem_image_of_mem _ (mem_singleton_self _)))
    exact image_subset_iff.mpr fun i hi => he i hi
      (mem_union_right _ (mem_image_of_mem _ (mem_singleton_self _)))
  have := card_le_card hs
  exact ⟨W,hw,hc,by unfold t at hb; omega⟩

theorem select (R : Readers C S) (hi : Function.Injective R.marker)
    (hS : S ⊆ arcInputs m) (hm : 21*(d+3) ≤ m)
    (hs : (8*d+4)*m < S.card) :
    ∃ W ⊆ S, S.card ≤ 5*W.card + (16*d+8)*m + 1 ∧
      ∃ L ⊆ S, Early R W L ∧ Room (Scope.vertices W) L d := by
  have hinj : Set.InjOn (filteredGate R) ↑S := by
    intro i hi' j hj' he
    change i ∈ S at hi'
    change j ∈ S at hj'
    rw [filteredGate_in _ _ hi',filteredGate_in _ _ hj'] at he
    exact congrArg Subtype.val (hi (Fin.ext he))
  obtain ⟨U,hu,he,ht⟩ := ordered_cut S (filteredGate R) hinj
    (S.card-((8*d+4)*m+1)) (Nat.sub_le _ _)
  let L := S \ U
  have hl : L.card + U.card = S.card := card_sdiff_add_card_eq_card hu
  obtain ⟨X,hx,hroom⟩ := reserve_controls (L:=L) (sdiff_subset.trans hS) (k:=d) (by omega)
  obtain ⟨T,hT,ht'⟩ := touching X
  obtain ⟨W,hw,hc,hv⟩ := fifth (U \ T) hm
  have hs' : W ⊆ U := hw.trans sdiff_subset
  refine ⟨W,hs'.trans hu,?_,L,sdiff_subset,fun i hi => ht i (hs' hi),hroom _ ?_ hv⟩
  · have hh : U.card ≤ (U \ T).card + T.card := card_le_card_sdiff_add_card
    linarith only [hh,hT,hc,Nat.mul_le_mul_right m hx,
      show U.card + ((8*d+4)*m+1)=S.card by omega]
  rw [Scope.vertices,disjoint_union_left]
  constructor
  · apply disjoint_left.mpr
    intro t h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (ht' i (mem_sdiff.mp (hw hi)).2).1
  apply disjoint_left.mpr
  intro t h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact (ht' i (mem_sdiff.mp (hw hi)).2).2

end QGCT.Quantum.Localize
