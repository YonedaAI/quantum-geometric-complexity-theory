module

public import QGCT.Quantum.CliffRebate

/-!
# Complementary color classes and their joint budget
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {x : BitString n} {g h q : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {S T : Finset (Fin n)} {e : ℕ} {U V L M : Finset (Fin C.size)} {B : Finset (Fin C.size)}
    {W : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

structure Tones (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size))
    (S : Finset (Fin n)) (b : Bool) (L M B W : Finset (Fin C.size)) :
    Prop extends D.Shade k P X Y T U V F S b L M B where
  other : D.Shade k P X Y T U V F (T \ S) (!b) (U \ L) (V \ M) W

open Fringe (tint)

lemma Six.tones (a : D.Six k P X Y T U V F) (hg : g ∈ U) :
    ∃ S b L M B W, D.Tones k P X Y T U V F S b L M B W ∧ g ∈ L := by
  choose! φ hφ using (fun g hg => a.internal_hue (g:=g) hg)
  let b := φ g
  have h₁ := a.shade hφ b
  have h₂ := a.shade hφ (!b)
  have comp (L : Finset (Fin C.size)) :
      L.filter (fun q => φ q = !b) = L \ L.filter (fun q => φ q = b) := by
    ext q
    cases e : φ q <;> cases b <;> simp [e]
  have ht : tint D U T (!b) = T \ tint D U T b := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hi,g,hg,_,he⟩ := mem_filter.mp hi
      refine mem_sdiff.mpr ⟨hi,?_⟩
      intro h
      obtain ⟨_,q,hq,_,hp⟩ := mem_filter.mp h
      have eq := a.unique_leaf _ (a.targets hi) _ hg _ hq he.left hp.left
      subst q
      exact (by decide : ∀ x : Bool, (!x) ≠ x) b (he.bit hp)
    rw [card_sdiff_of_subset (show tint D U T b ⊆ T from filter_subset _ _),a.size]
    have := a.tinted
    cases b <;> simp only [Bool.not_false,Bool.not_true] <;> omega
  rw [ht,comp U,comp V] at h₂
  exact ⟨_,_,_,_,_,_,⟨h₁,h₂⟩,mem_filter.mpr ⟨hg,rfl⟩⟩

namespace Tones

variable (a : D.Tones k P X Y T U V F S b L M B W)

include a

lemma covers : F.card ≤ B.card + W.card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro g hg
  obtain ⟨q,hq,he⟩ := a.from_inside hg
  have hn : g ∉ U ∪ V := notMem_union.mpr
    ⟨a.outside_inputs hg,fun h => a.below_clear h (a.fresh hg)⟩
  by_cases ht : q ∈ M
  · exact mem_union_left _ ((mem_union.mp (a.after _ (mem_union_right _ ht) he)).resolve_right hn)
  exact mem_union_right _ ((mem_union.mp (a.other.after _
    (mem_union_right _ (mem_sdiff.mpr ⟨hq,ht⟩)) he)).resolve_right hn)

lemma joint (hs : S.Nonempty) (ht : (T \ S).Nonempty) :
    F.card ≤ 3 ∧ 2*S.card + F.card ≤ B.card + M.card + 5 ∧
      2*(T \ S).card + F.card ≤ W.card + (V \ M).card + 5 := by
  have h₁ := card_sdiff_add_card_eq_card a.chosen
  have h₂ := card_sdiff_add_card_eq_card a.sites
  have := a.size
  have := a.five
  have := card_pos.mpr hs
  have := card_pos.mpr ht
  have := a.spare hs (by omega)
  have := a.other.spare ht (by omega)
  have := a.covers
  omega

lemma small (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (hex : D.ExcludesUniform k P X Y) (hs : S.Nonempty) : F.card ≤ 3 := by
  by_cases ht : (T \ S).Nonempty
  · exact (a.joint hs ht).1
  have he : S.card = 6 := by
    have := card_sdiff_add_card_eq_card a.chosen
    have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ht)
    have := a.size
    omega
  have hm : M.card = 5 := by
    have h : V ⊆ M := by
      intro q hq
      by_contra hn
      exact ht (a.other.touched _ (mem_union_right _ (mem_sdiff.mpr ⟨hq,hn⟩)))
    rw [Subset.antisymm a.sites h,a.five]
  exact a.full hr hk hP hex he hm

end Tones

end QGCT.Quantum.Residual.Frame
