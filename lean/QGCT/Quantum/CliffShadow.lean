module

public import QGCT.Quantum.CliffTip

/-!
# A closed subset behind a two-user terminal
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {x : BitString n} {g h q u v : Fin C.size} {Y : Finset (Fin C.size)} {T : Finset (Fin n)}
    {e : ℕ} {U V M : Finset (Fin C.size)} {r t : Fin C.size} {F : Finset (Fin C.size)}

open scoped Classical

namespace Tip

variable (a : D.Tip k P X Y T U V F v)

include a

/-- At most one site other than the terminal can have a direct exit. -/
lemma earlier : ∃ q ∈ V, q ≠ v ∧ ∀ g ∈ V, g ≠ q → ∀ h ∈ D.exits g, h ∈ F → h ∈ D.exits v := by
  by_cases he : (F \ D.exits v).Nonempty
  · obtain ⟨h,hh⟩ := he
    obtain ⟨q,hq,he⟩ := a.from_inside (mem_sdiff.mp hh).1
    refine ⟨q,hq,fun e => (mem_sdiff.mp hh).2 (e ▸ he),?_⟩
    intro g _ hn t ht hf
    by_contra h
    have eq := card_le_one.mp a.outside_bound _ hh _ (mem_sdiff.mpr ⟨hf,h⟩)
    subst t
    exact hn (a.reader_unique hq he (a.fresh hf) ht)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (V.erase v).card by rw [card_erase_of_mem a.last,a.five];decide)
  exact ⟨_,(mem_erase.mp hq).2,(mem_erase.mp hq).1,
    fun _ _ _ _ _ hf => by_contra fun h => he ⟨_,mem_sdiff.mpr ⟨hf,h⟩⟩⟩

lemma shelter (hp : D.Repeated k X Y (D.exits v)) (_hq : q ∈ V) (hn : q ≠ v) :
    ∃ M ⊆ V, v ∈ M ∧ q ∉ M ∧ (∀ g ∈ M, D.exits g ∩ V ⊆ M) ∧
      ∃ g ∈ U, D.exits g ⊆ M := by
  let A := V.powerset.filter fun M =>
    v ∈ M ∧ q ∉ M ∧ ∀ g ∈ M, D.exits g ∩ V ⊆ M
  have hA : ({v} : Finset _) ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr a.last),
      mem_singleton_self _,fun h => hn (mem_singleton.mp h),?_⟩
    intro g hg t ht
    rw [mem_singleton.mp hg] at ht
    exact (a.below_clear (mem_inter.mp ht).2 (a.fresh (a.top (mem_inter.mp ht).1))).elim
  obtain ⟨M,hm,hmax⟩ := exists_max_image A Finset.card ⟨_,hA⟩
  obtain ⟨hs,hv,he,hcl⟩ := mem_filter.mp hm
  have hm := mem_powerset.mp hs
  obtain ⟨r,hr,hmin⟩ := exists_min_image M id ⟨v,hv⟩
  have pred (x) (hx : x ∈ V) (hex : r ∈ D.exits x) : x = q := by
    by_contra e
    have h₀ : x ∉ M := fun h => (exit_lt hex).not_ge (hmin _ h)
    have hx' : insert x M ∈ A := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hm),
        mem_insert_of_mem hv,fun h => he ((mem_insert.mp h).resolve_left (Ne.symm e)),?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|h
      · intro u hu
        have eq := card_le_one.mp (a.single hp hx) _ hu _ (mem_inter.mpr ⟨hex,hm hr⟩)
        exact mem_insert_of_mem (eq.symm ▸ hr)
      exact (hcl _ h).trans (subset_insert _ _)
    have := hmax _ hx'
    rw [card_insert_of_notMem h₀] at this
    omega
  have user (g) (hg : g ∈ U) (hr' : r ∈ D.exits g) : D.exits g ⊆ M := by
    obtain ⟨u,_,hu⟩ := a.next hg
    rw [hu] at hr' ⊢
    exact singleton_subset_iff.mpr (mem_singleton.mp hr' ▸ hr)
  refine ⟨M,hm,hv,he,hcl,?_⟩
  obtain ⟨g,hg,h,hh,ne,e₁,e₂⟩ := a.inputs_at (hm hr)
  rcases mem_union.mp hg with h|hg
  · exact ⟨_,h,user _ h e₁⟩
  rcases mem_union.mp hh with h|hh
  · exact ⟨_,h,user _ h e₂⟩
  exact (ne ((pred _ hg e₁).trans (pred _ hh e₂).symm)).elim

end Tip

end QGCT.Quantum.Residual.Frame
