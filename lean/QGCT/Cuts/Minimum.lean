module

public import QGCT.Cuts.Threshold

/-!
# Small green sets force many independent distinguishing projections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

namespace Bound

variable (h : Bound U x F v δ)

include h

theorem minimum (hB : B ⊆ U) (hx : x ∈ B) (hg : Green U v δ B) :
    ∃ M ⊆ B, x ∈ M ∧ 3*U.card < 7*M.card ∧ U.card ≤ 5*(cutting F M).card ∧
      ∀ D ∈ cutting F M, Typical U M D := by
  let T := B.powerset.filter fun A => x ∈ A ∧ Green U v δ A
  have hn : T.Nonempty := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl B),hx,hg⟩⟩
  obtain ⟨M,hm,hmin⟩ := exists_min_image T card hn
  obtain ⟨hs,hmx,hmv⟩ := mem_filter.mp hm
  have hmb := mem_powerset.mp hs
  have hmu := hmb.trans hB
  have hits (D : Finset X) (hD : D ∈ cutting F M) : Rich U x F ∧ Typical U M D := by
    obtain ⟨hd,hc⟩ := mem_filter.mp hD
    have hsub : M ∩ D ⊆ M := inter_subset_left
    have hlt : (M ∩ D).card < M.card := card_lt_card ⟨hsub,fun ht => hc (ht.trans inter_subset_right)⟩
    have hbad : ¬ Green U v δ (M ∩ D) := fun he =>
      hlt.not_ge (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans hmb),
        mem_inter.mpr ⟨hmx,(h.oriented D hd).2⟩,he⟩))
    apply h.ordinary M hmu D hd
    have hh : ((M ∩ D).card:ℝ) + 1 ≤ M.card := by exact_mod_cast hlt
    unfold Green at hbad hmv
    exact lt_max_of_lt_left (by linarith [mul_le_mul_of_nonneg_right hh h.pos.le])
  have hy : ∃ y ∈ M, y ≠ x := by
    by_contra! ha
    have he : M = {x} := Subset.antisymm (fun y h' => mem_singleton.mpr (ha y h'))
      (singleton_subset_iff.mpr hmx)
    exact h.red (he ▸ hmv)
  obtain ⟨y,hy,hne⟩ := hy
  obtain ⟨D,hd,hd'⟩ := h.separates y (hmu hy) hne
  obtain ⟨hr,ht⟩ := hits D (mem_filter.mpr ⟨hd,fun he => hd' (he hy)⟩)
  exact ⟨M,hmb,hmx,ht.1,hr.2 M hmu hmx ht.1,fun E he => (hits E he).2⟩

theorem large (hB : B ⊆ U) (hx : x ∈ B) (hg : Green U v δ B) :
    3*U.card < 7*B.card := by
  obtain ⟨_,hs,_,hh,_⟩ := h.minimum hB hx hg
  exact hh.trans_le (Nat.mul_le_mul_left _ (card_le_card hs))

end Bound

theorem small_inter {E : Finset X} (hm : M ⊆ D) (hs : 7*D.card < 4*U.card)
    (ht : Typical U M E) : 7*(D ∩ E).card ≤ 3*U.card := by
  have hh : D ∩ E ⊆ M ∩ E ∪ (D \ M) := by
    intro z hz
    obtain ⟨hd,he⟩ := mem_inter.mp hz
    by_cases hx : z ∈ M
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,he⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hd,hx⟩)
  have hu := (card_le_card hh).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hm] at hu
  obtain ⟨h₁,_,_,h₂⟩ := ht
  omega

end QGCT.Cuts
