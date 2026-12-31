module

public import QGCT.Gap.CutForecast

/-!
# Adaptive exposure of one finite set of inputs

As long as at most t true entries have been fixed, all other
entries under test remain essential. This is enough to obtain
the premium, even if higher counts make the output constant.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c : ℕ} {ρ : BitString m → BitString n} {r s : ℝ}
  {f : BooleanFunction n} {u : BooleanFunction m} {i : Fin n}

structure Score (f : BooleanFunction n) (r : ℝ) : Prop where
  credit : Credit f r
  onto : Function.Surjective f

theorem Score.mono (h : Score f r) (hs : s ≤ r) : Score f s :=
  ⟨h.credit.mono hs,h.onto⟩

variable {I : Type*} [DecidableEq I] {D : Finset I} {t : ℕ}
  {F : Finset I → Finset I → BooleanFunction n} {v : I → Fin n}

structure Segment (D : Finset I) (t : ℕ) (v : I → Fin n)
    (F : Finset I → Finset I → BooleanFunction n) : Prop where
  essential : ∀ A ⊆ D, ∀ B ⊆ A, B.card ≤ t → ∀ i ∈ D \ A, Uses (F A B) (v i)
  next : ∀ A ⊆ D, ∀ B ⊆ A, B.card ≤ t → ∀ i ∈ D \ A, ∀ a : Bool,
    F A B ∘ pin (v i) a = F (insert i A) (if a then insert i B else B)

theorem Segment.partial (h : Segment D t v F) (hd : ∀ B ⊆ D, B.card ≤ t → Score (F D B) r)
    {A B : Finset I} (ha : A ⊆ D) (hb : B ⊆ A) (he : B.card ≤ t) :
    Score (F A B) (r+(D \ A).card+premium (D \ A).card (t-B.card)) := by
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
  refine ⟨?_,surjective_of_uses hu⟩
  have hel : F A B ∘ pin (v i) false = F (insert i A) B := h.next A ha B hb he i hi' false
  have hl := Segment.partial h hd (insert_subset hi ha) (hb.trans (subset_insert i A)) he
  rw [← hel] at hl
  rw [hc,Nat.cast_add,Nat.cast_one]
  by_cases hex : t = B.card
  · apply (hl.credit.single hl.onto hu).mono
    rw [hex,Nat.sub_self]
    have hv : Real.sqrt (variance (D \ insert i A).card 0) + 1 ≤
        Real.sqrt (variance ((D \ insert i A).card+1) 0) := by
      let k := (D \ insert i A).card
      have hw : Real.sqrt (variance k 0) ≤ (k:ℝ)+1/2 := by
        apply Real.sqrt_le_iff.mpr
        constructor
        · positivity
        unfold variance
        push_cast
        nlinarith only []
      apply Real.le_sqrt_of_sq_le
      change (Real.sqrt (variance k 0)+1)^2 ≤ variance (k+1) 0
      rw [add_sq,Real.sq_sqrt (var_pos k 0)]
      unfold variance at hw ⊢
      push_cast at hw ⊢
      ring_nf at hw ⊢
      linarith only [hw]
    unfold premium
    push_cast
    linarith only [hv]
  have her : F A B ∘ pin (v i) true = F (insert i A) (insert i B) :=
    h.next A ha B hb he i hi' true
  have hcard := card_insert_of_notMem (show i ∉ B from fun hij => hn (hb hij))
  have hr := Segment.partial h hd (insert_subset hi ha) (insert_subset_insert i hb)
    (by rw [hcard]; omega)
  rw [← her,hcard] at hr
  have hv : ∀ a, Function.Surjective (F A B ∘ pin (v i) a) := by
    rintro (_|_)
    · exact hl.onto
    exact hr.onto
  apply (Credit.pivot hu hv hl.credit hr.credit).mono
  rw [show t-B.card = t-(B.card+1)+1 by omega]
  linarith only [premium_step (D \ insert i A).card (t-(B.card+1))]
termination_by (D \ A).card
decreasing_by all_goals omega

theorem Segment.bound (h : Segment D t v F) (hd : ∀ B ⊆ D, B.card ≤ t → Score (F D B) r) :
    Score (F ∅ ∅) (r+D.card+premium D.card t) := by
  simpa using h.partial hd (empty_subset D) (empty_subset _) (Nat.zero_le t)

end QGCT.Gap.Slices.Cut.Cover
