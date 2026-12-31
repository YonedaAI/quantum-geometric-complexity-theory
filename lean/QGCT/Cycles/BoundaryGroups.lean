module

public import QGCT.Cycles.BoundaryModel

/-!
# Parity cancellation and the groups detected by a visible set
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

variable {w : Finset α → Finset α} {p : α → Option α}

def Hits (T : Finset α) (p : α → Option α) (S : Set α) :=
  ∀ i∈T, ∃ j∈S, p j=some i

omit [Fintype α] in
theorem Hits.card (hh : Hits T p U) : T.card≤U.card := by
  have ht : T.image some ⊆ U.image p := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr (hh k hk)
  have hl := card_le_card ht
  rw [card_image_of_injective _ (Option.some_injective α)] at hl
  exact hl.trans card_image_le

omit [Fintype α] in
theorem Parametrized.ignore (hw : Parametrized T w p)
    (hi : i∈T) (hh : ∀ j∈U, p j≠some i) (hx : V⊆T) :
    U ⊆ w V ↔ U ⊆ w (insert i V) := by
  have he (j) (hj : j∈U) : j∈w V ↔ j∈w (insert i V) := by
    apply ((hw.2.2 j).2 V hx _ (insert_subset hi hx)).mpr
    intro k hk
    have hn : k≠i := by rintro rfl;exact hh j hj hk
    simp [hn]
  exact ⟨fun h j hj => (he j hj).mp (h hj),fun h j hj => (he j hj).mpr (h hj)⟩

omit [Fintype α] in
theorem Parametrized.cancel (hw : Parametrized T w p)
    (hh : ¬ Hits T p U) (b : ℤ) : model T w b U=0 := by
  unfold Hits at hh
  push Not at hh
  obtain ⟨i,hi,hh⟩ := hh
  let f := fun X : Finset α => kernel U (w X) * ((-1)^X.card*b)
  have he := sum_powerset_insert (notMem_erase i T) f
  rw [insert_erase hi,← sum_add_distrib] at he
  change ∑ X∈T.powerset, f X=0
  rw [he]
  apply sum_eq_zero
  intro X hx
  have hs := mem_powerset.mp hx
  have hn := notMem_mono hs (notMem_erase _ _)
  have ht : X⊆T := hs.trans (erase_subset _ _)
  have hk : kernel U (w X)=kernel U (w (insert i X)) := by
    simp only [kernel,hw.ignore hi hh ht]
  unfold f
  rw [hk,card_insert_of_notMem hn,pow_succ]
  ring

omit [Fintype α] in
theorem Parametrized.order (hw : Parametrized T w p) (b : ℤ) :
    MinOrder (model T w b) T.card :=
  fun _ hu => hw.cancel (fun hh => (Nat.not_le.mpr hu) hh.card) b

omit [Fintype α] in
theorem Parametrized.restrict_injective (hw : Parametrized T w p)
    (hh : Hits T p V) {X Y : Finset α} (hx : X⊆T) (hy : Y⊆T)
    (he : w X∩V=w Y∩V) : X=Y := by
  ext i
  by_cases hi : i∈T
  · obtain ⟨j,hj,hp⟩ := hh i hi
    have hmem : j∈w X ↔ j∈w Y := by
      have hv : j∈V := hj
      simpa only [mem_inter,hv,and_true] using (show j∈w X∩V ↔ j∈w Y∩V by rw [he])
    exact ((hw.2.2 j).2 X hx Y hy).mp hmem i hp
  exact iff_of_false (notMem_mono hx hi) (notMem_mono hy hi)

theorem Parametrized.generates (hw : Parametrized T w p) (hb : b≠0) :
    Generates (model T w b) (Hits T p) := by
  intro S
  constructor
  · intro hh
    let V := S.toFinset
    have ht : Hits T p V := by unfold V; rwa [Set.coe_toFinset]
    let Y := w ∅ ∩ V
    have he := model_value T w b V Y
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at he
    · simp only [Y,↓reduceIte,card_empty,pow_zero,one_mul] at he
      have hn : valAt (model T w b) V Y≠0 :=
        fun h => hb (he.symm.trans (by rw [h,mul_zero]))
      obtain ⟨U,hu,hu'⟩ := exists_ne_zero_of_sum_ne_zero hn
      refine ⟨U,?_,fun h => hu' (by simp [h])⟩
      intro j hj
      exact Set.mem_toFinset.mp (mem_powerset.mp hu hj)
    intro X hx hn
    exact ite_eq_right (fun h => hn
      (hw.restrict_injective ht (mem_powerset.mp hx) (empty_subset _) h))
  rintro ⟨U,hu,hn⟩
  have hh : Hits T p U := Classical.byContradiction (fun h => hn (hw.cancel h _))
  intro i hi
  obtain ⟨j,hj,hp⟩ := hh i hi
  exact ⟨j,hu hj,hp⟩

end Boundary

end Signed

end Switching

end QGCT.Cycles
