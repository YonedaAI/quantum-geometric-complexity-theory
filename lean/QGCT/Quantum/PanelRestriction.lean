module

public import QGCT.Quantum.PanelReadout

/-!
# Simultaneous projections and all sparse local prescriptions

One function supplies the full family of three-coordinate projections
on every vertex set missing at least twenty vertices. Its projections
allow even the two coordinates in the conjunction to meet. Every
remaining bit of the square is arbitrary.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

open QGCT.Quantum.Shield

variable {X : Finset (Fin m)} {r s : Fin 6} {t : Fin 6 → Fin m}

open QGCT.Quantum.Scope

variable {i j l : Fin (m*m)} {k : ℕ}

theorem Program.project {f : BooleanFunction (m*m)} (h : Program f) (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hxi : i ∈ internal X) (hxj : j ∈ internal X) (hxl : l ∈ internal X)
    (hm : X.card+20 ≤ m) :
    ∃ z : BitString (m*m), ∀ x, f (splice X x z) =
      ((x i && x l) || x j) := by
  obtain ⟨⟨a,v⟩,hav,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨g,d⟩,hgd,rfl⟩ := mem_image.mp hj
  obtain ⟨⟨b,e⟩,hbe,rfl⟩ := mem_image.mp hl
  obtain ⟨ha,hv⟩ := internal_iff.mp hxi
  obtain ⟨hg,hd⟩ := internal_iff.mp hxj
  obtain ⟨hb,he⟩ := internal_iff.mp hxl
  exact h.selector ha hv hg hd hb he (mem_activeArcs.mp hav).1 (mem_activeArcs.mp hgd).1
    (mem_activeArcs.mp hbe).1 hm

theorem Program.rows {f : BooleanFunction (m*m)} (h : Program f) (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (h₁ : l ≠ i) (h₂ : l ≠ j) (R : Finset (Fin (m*m))) (z : BitString (m*m))
    (hm : (vertices R).card+26 ≤ m) :
    ThreeRows f i j l R z := by
  let S := ({i,j,l} : Finset (Fin (m*m)))
  let X := vertices R ∪ vertices S
  have hc : S.card ≤ 3 := by
    have := card_insert_le i ({j,l} : Finset _)
    have := card_insert_le j ({l} : Finset _)
    have := card_singleton l
    unfold S
    omega
  have hX : X.card+20 ≤ m := by
    have := vertices_card S
    have := card_union_le (vertices R) (vertices S)
    unfold X
    omega
  have hR : R ⊆ internal X := (vertices_internal _).trans (internal_mono subset_union_left)
  have hS : S ⊆ internal X := (vertices_internal _).trans (internal_mono subset_union_right)
  obtain ⟨w,hw⟩ := h.project hi hj hl (hS (by simp [S])) (hS (by simp [S]))
    (hS (by simp [S])) hX
  refine ⟨splice X z w, fun _ h => own _ _ (hR h),?_⟩
  intro a b c
  have ht : table i j l (splice X z w) a b c = splice X (table i j l z a b c) w := by
    funext t
    by_cases ht : t ∈ S
    · rw [own _ _ (hS ht)]
      simp only [table, own _ _ (hS ht)]
    simp only [S,mem_insert,mem_singleton,not_or] at ht
    simp [table,splice,ht.1,ht.2.1,ht.2.2]
  rw [ht,hw]
  simp [table,hne.symm,h₁,h₂]

theorem Program.restricted {f : BooleanFunction (m*m)} (h : Program f) (T : Finset (Fin (m*m))) (z : BitString (m*m))
    (hm : (vertices T).card+6*k+26 ≤ m) : Panels (fun x => f (mix T z x)) (free T) k := by
  refine ⟨sdiff_subset,?_⟩
  intro i hi j hj l hl hij ho R hir hjr hlr hc x
  obtain ⟨hi,hit⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hjt⟩ := mem_sdiff.mp hj
  obtain ⟨hl,hlt⟩ := mem_sdiff.mp hl
  have hm' : (vertices (T ∪ R)).card+26 ≤ m := by
    rw [vertices_union]
    have := vertices_card R
    have := card_union_le (vertices T) (vertices R)
    omega
  obtain ⟨w,hw,he⟩ := h.rows hi hj hl hij (distinct hl ho).1 (distinct hl ho).2 (T ∪ R) (mix T z x) hm'
  let base (t) := if t ∈ R then x t else w t
  refine ⟨base,fun _ h => ite_eq_left h,?_⟩
  intro a b c
  have heq : mix T z (table i j l base a b c) = table i j l w a b c := by
    funext t
    by_cases ht : t ∈ T
    · have ht' := hw t (mem_union_left _ ht)
      simp [mix,table,ht,ne_of_mem_of_not_mem ht hit,ne_of_mem_of_not_mem ht hjt,
        ne_of_mem_of_not_mem ht hlt,ht']
    have ht' : base t = w t := by
      by_cases hr : t ∈ R
      · simpa [base,mix,hr,ht] using (hw t (mem_union_right _ hr)).symm
      exact ite_eq_right hr
    simp [mix,table,ht,ht']
  exact (congrArg f heq).trans (he a b c)


theorem project (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hxi : i ∈ internal X) (hxj : j ∈ internal X) (hxl : l ∈ internal X)
    (hm : X.card+20 ≤ m) :
    ∃ z : BitString (m*m), ∀ x, accept m (splice X x z) =
      ((x i && x l) || x j) :=
  (basic m).project hi hj hl hxi hxj hxl hm

theorem rows (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (h₁ : l ≠ i) (h₂ : l ≠ j) (R : Finset (Fin (m*m))) (z : BitString (m*m))
    (hm : (vertices R).card+26 ≤ m) :
    ThreeRows (accept m) i j l R z :=
  (basic m).rows hi hj hl hne h₁ h₂ R z hm

theorem restricted (T : Finset (Fin (m*m))) (z : BitString (m*m))
    (hm : (vertices T).card+6*k+26 ≤ m) : Panels (fun x => accept m (mix T z x)) (free T) k :=
  (basic m).restricted T z hm

end QGCT.Quantum.Panel
