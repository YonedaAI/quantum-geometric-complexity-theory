module

public import QGCT.Quantum.RidgeReturn

/-!
# Matching boundary returns to distinct trapped leaves
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q v : Fin C.size} {b : Bool} {Y H : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)} {U V : Finset (Fin C.size)}
    {r t l : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Fringe

variable (a : D.Fringe k P X Y T U V F)

include a

/-- Every restricted family of returning readers is bounded by any
set containing all their opposite leaves. -/
lemma limited (hH : H ⊆ F ∩ D.marks T)
    (hW : ∀ g ∈ U, ∀ i ∈ T, ∀ r ∈ H, D.Twins i g r → g ∈ W) : H.card ≤ W.card := by
  rcases eq_empty_or_nonempty H with e|⟨r,hr⟩
  · simp [e]
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by rw [a.size];decide)
  let _ : Nonempty (Fin n) := ⟨i⟩
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  have paired (r) (hr : r ∈ H) : ∃ i ∈ T, ∃ g ∈ U, D.Twins i g r := by
    obtain ⟨hf,hm⟩ := mem_inter.mp (hH hr)
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hm
    obtain ⟨g,hg,he⟩ := a.represented hi
    exact ⟨_,hi,_,hg,he,h,ne_of_mem_of_not_mem hg (a.outside_inputs hf)⟩
  choose! f hf g hg ht using paired
  have hw : H.image g ⊆ W :=
    image_subset_iff.mpr fun r h => hW _ (hg _ h) _ (hf _ h) _ h (ht _ h)
  have hj : Set.InjOn g (↑H : Set (Fin C.size)) := by
    intro r hr t ht' he
    have h₁ := ht r hr
    have h₂ := ht t ht'
    rw [he] at h₁
    have h := independent.single a.toRegular.independent (a.targets (hf _ hr))
      (a.targets (hf _ ht')) h₁.first h₂.first
    rw [h] at h₁
    have hm := h₁.second
    rw [a.twins (mem_sdiff.mp (a.targets (hf _ ht'))).1 h₂] at hm
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left h₁.ne.symm)
  exact (card_image_of_injOn hj).symm.le.trans (card_le_card hw)

end Fringe

namespace Fold

variable (a : D.Fold k P X Y T b U V F g h t q v)

include a

lemma early_returns (hl : l ∈ U) (he : l < v) :
    ∃ i ∈ T, ∃ r ∈ F ∩ D.marks T, D.Twins i l r := by
  by_contra! hn
  have hh := a.limited (W:=U \ insert l (D.exits v)) (H:=F ∩ D.marks T) le_rfl (by
    intro g hg i hi r hr ht
    refine mem_sdiff.mpr ⟨hg,?_⟩
    intro e
    rcases mem_insert.mp e with rfl|e
    · exact hn _ hi _ hr ht
    exact a.avoids e hi ht.first hr ht.second)
  have h₁ : l ∉ D.exits v := fun h => he.not_ge (exit_lt h).le
  have h₂ : (F ∩ D.marks T).card = 3 := by
    rw [a.returns_at]
    simp [a.gh,a.tg.symm,a.th.symm]
  rw [card_sdiff_of_subset (insert_subset hl a.trapped),card_insert_of_notMem h₁,a.five] at hh
  have := a.leaves
  omega

end Fold

end QGCT.Quantum.Residual.Frame
