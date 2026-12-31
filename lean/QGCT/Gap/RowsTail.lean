module

public import QGCT.Gap.RowsPivot

/-!
# Charging the remaining rows

For each unprocessed, unprotected row every other unprotected
vertex is an essential head, even if its own row was processed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}

def remainder (U V : Finset (Fin m)) := U.biUnion fun i => (V.erase i).image (arc i)

theorem count_remainder (U V : Finset (Fin m)) (h : U ⊆ V) :
    (remainder U V).card = U.card * (V.card - 1) := by
  have hh : (U : Set _).PairwiseDisjoint (fun i => (V.erase i).image (arc i)) := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨b,_,he⟩ := mem_image.mp h₂
    exact hn (arc_eq.mp he).1.symm
  rw [remainder,card_biUnion hh]
  calc
    _ = ∑ _i ∈ U, (V.card-1) := sum_congr rfl fun i hi => by
      rw [card_image_of_injective _ (arc_inj i),card_erase_of_mem (h hi)]
    _ = _ := by simp

theorem score_of_support {n l : ℕ} {f : BooleanFunction n} {D : Finset (Fin n)}
    (h : ∀ e ∈ D, Uses f e) (hl : l ≤ D.card) (hp : 0 < l) :
    Score f ((l:ℝ)-1) := by
  obtain ⟨e,he⟩ := card_pos.mp (hp.trans_le hl)
  exact ⟨(Credit.support D h).mono (sub_le_sub_right (Nat.cast_le.mpr hl) _),
    surjective_of_uses (h e he)⟩

theorem tail (hs : Room C H) (hz : Safe C H z) (hc : Clean C H z M)
    (hp : 0 < (m-k-H.card)*(m-k-1)) :
    Score (test M) (↑((m-k-H.card)*(m-k-1):ℕ)-1 : ℝ) := by
  let V := univ \ univ.image z
  let U := V \ H
  have hv : m-k ≤ V.card := by
    unfold V
    rw [card_sdiff_of_subset (subset_univ _),card_fin]
    exact Nat.sub_le_sub_left (by simpa using (card_image_le (s := univ) (f := z))) _
  have hu : m-k-H.card ≤ U.card := by
    apply le_trans (Nat.sub_le_sub_right hv _)
    exact le_card_sdiff _ _
  have hn : ∀ i ∈ V, i ≠ z (C i) := by
    intro i hi he
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨C i,mem_univ _,he.symm⟩)
  apply score_of_support (D := remainder U V) _ _ hp
  · intro e he
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact (hc.admissible hi').essential hs (hc.mono (subset_insert _ _)) hz hi'
      (hn i hi) (hn j hj) hne.symm (hc.free hi' _)
  rw [count_remainder U V sdiff_subset]
  exact Nat.mul_le_mul hu (Nat.sub_le_sub_right hv _)

end QGCT.Gap.Slices.Cut.Rows
