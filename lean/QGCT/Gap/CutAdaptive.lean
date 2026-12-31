module

public import QGCT.Gap.CutFund

/-!
# Adaptive testing with rounding at every branch
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c : ℕ} {ρ : BitString m → BitString n} {r s : ℝ}
  {f : BooleanFunction n} {u : BooleanFunction m} {i : Fin n}

variable {N d t : ℕ}

variable {I : Type*} [DecidableEq I] {D : Finset I}
  {F : Finset I → Finset I → BooleanFunction n} {v : I → Fin n}

theorem Segment.funding (h : Segment D t v F)
    (hd : ∀ B ⊆ D, B.card ≤ t → Fund (F D B) N (c:ℝ))
    {A B : Finset I} (ha : A ⊆ D) (hb : B ⊆ A) (he : B.card ≤ t) :
    Fund (F A B) N (↑(c+N*(D \ A).card+boost N (D \ A).card (t-B.card):ℕ):ℝ) := by
  by_cases eq : A = D
  · subst A
    simpa using hd B hb he
  obtain ⟨i,hi,hn⟩ := (ssubset_iff_of_subset ha).mp (ssubset_of_subset_of_ne ha eq)
  have hc : (D \ A).card = (D \ insert i A).card + 1 := by
    rw [card_sdiff_of_subset ha,card_sdiff_of_subset (insert_subset hi ha),card_insert_of_notMem hn]
    have := card_lt_card (ssubset_iff_of_subset ha |>.mpr ⟨i,hi,hn⟩)
    omega
  have hi' := mem_sdiff.mpr ⟨hi,hn⟩
  have hu := h.essential A ha B hb he i hi'
  have hel : F A B ∘ pin (v i) false = F (insert i A) B := h.next A ha B hb he i hi' false
  have hl := Segment.funding h hd (insert_subset hi ha) (hb.trans (subset_insert i A)) he
  rw [← hel] at hl
  rw [hc,Nat.mul_succ]
  by_cases hex : t = B.card
  · apply (hl.single hu).mono
    apply Nat.cast_le.mpr
    simp [hex,Nat.add_assoc]
  have her : F A B ∘ pin (v i) true = F (insert i A) (insert i B) :=
    h.next A ha B hb he i hi' true
  have hcard := card_insert_of_notMem (show i ∉ B from fun hij => hn (hb hij))
  have hr := Segment.funding h hd (insert_subset hi ha) (insert_subset_insert i hb)
    (by rw [hcard]; omega)
  rw [← her,hcard] at hr
  apply (Fund.pivot hu hl hr).mono
  apply Nat.cast_le.mpr
  rw [show t-B.card = t-(B.card+1)+1 by omega,boost]
  omega
termination_by (D \ A).card
decreasing_by all_goals omega

theorem Segment.batch (h : Segment D t v F)
    (hd : ∀ B ⊆ D, B.card ≤ t → Fund (F D B) N r) :
    Fund (F ∅ ∅) N (r+N*(D.card:ℝ)+boost N D.card t) := by
  have he (B) (hb : B ⊆ D) (hh : B.card ≤ t) : Fund (F D B) N (⌈r⌉₊:ℝ) := by
    have p := hd B hb hh
    exact ⟨by rw [Nat.ceil_natCast];exact @p.bound,p.onto⟩
  have hs := h.funding he (empty_subset D) (empty_subset _) (Nat.zero_le t)
  simp only [sdiff_empty,card_empty,Nat.sub_zero] at hs
  apply hs.mono
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  linarith only [Nat.le_ceil r]

end QGCT.Gap.Slices.Cut.Cover
