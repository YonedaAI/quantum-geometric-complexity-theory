module

public import QGCT.Quantum.CliffShadow

/-!
# A repeated pair alone cannot constitute the terminal exits
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {g h q v : Fin C.size} {b c : Bool} {Y : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {U V M : Finset (Fin C.size)} {r s t : Fin C.size}
    {W : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

namespace Tip

variable (a : D.Tip k P X Y T U V F v)

include a

lemma distinct (hc : (D.exits v).card = 2) : ¬D.Repeated k X Y (D.exits v) := by
  intro hp
  obtain ⟨q,hq,hn,hkeep⟩ := a.earlier
  obtain ⟨M,hm,hv,he,hc',g,hg,hg'⟩ := a.shelter hp hq hn
  have hs : M ⊂ V := ⟨hm,fun h => he (h hq)⟩
  have ht : D.Basin k P X Y {g} M := by
    refine ⟨a.toClearQuads,singleton_subset_iff.mpr (a.direct hg),hm.trans a.middle,?_,?_,?_⟩
    · intro t h
      rw [mem_singleton.mp h]
      exact hg'
    · intro t h r hr hu
      exact hc' _ h (mem_inter.mpr ⟨hr,a.closed _ (hm h) _ hr hu⟩)
    intro _ _ _ h _ e _ _
    exact (mem_singleton.mp h).trans (mem_singleton.mp e).symm
  have hsub : M.card ≤ 4 := by have := card_lt_card hs;have := a.five;omega
  have hg₀ : D.TerminalPair k X Y {g} M := by
    have hp' := hp
    obtain ⟨i,hi,s,hs,t,ht,h⟩ := hp
    have eq : D.readers (.input i) = D.exits v := by
      rw [a.twins (mem_sdiff.mp hi).1 h]
      exact eq_of_subset_of_card_le (insert_subset hs (singleton_subset_iff.mpr ht))
        (by rw [card_pair h.ne,hc])
    refine ⟨by simp,hsub,fun _ h => a.clear (hm h),v,hv,fun _ h => a.latest _ (hm h),
      i,hi,eq.le,?_⟩
    intro r hr t he'
    rcases mem_union.mp (a.plain hp' (hm hr) he') with hf|hV
    · exact mem_union_right _ (eq.ge (hkeep _ (hm hr) (ne_of_mem_of_not_mem hr he) _ he' hf))
    exact mem_union_left _ (mem_union_right _ (hc' _ hr (mem_inter.mpr ⟨he',hV⟩)))
  obtain ⟨j,hj,hr⟩ := mem_biUnion.mp (a.marks hg)
  have hin : j ∈ D.incoming k X Y {g} := mem_inter.mpr
    ⟨origin (a.targets hj) (mem_singleton_self _) hr,(a.leaves_clear hp).1 hj⟩
  exact (card_pos.mpr ⟨_,hin⟩).ne' (ht.no_incoming hg₀ a.screens)

/-- A private child of a two-user terminal would give a two-label
reverse assignment. A return directly from the terminal to the same
leaf is independently impossible. -/
lemma private_child (hc : (D.exits v).card = 2)
    (hq : q ∈ U ∪ V) (he : v ∈ D.exits q) (hu : D.exits q = {v}) : False := by
  apply a.distinct hc
  refine a.repeated (W:={q,v}) (insert_subset hq (singleton_subset_iff.mpr (mem_union_right _ a.last))) ?_
    a.top (card_pos.mp (by omega)) (by omega) (Or.inr ⟨?_,by rw [card_pair (exit_lt he).ne];omega⟩)
  · intro g hg
    rcases mem_insert.mp hg with rfl|e
    · rw [hu]
      exact singleton_subset_iff.mpr (mem_union_right _ (by simp))
    rw [mem_singleton.mp e]
    exact subset_union_left
  intro i hi g hg hr t ht ht'
  have hu : g ∈ U := by
    have h : g ∈ U ∪ V := insert_subset hq (singleton_subset_iff.mpr
      (mem_union_right _ a.last)) hg
    exact (mem_union.mp h).resolve_right fun h => a.below_clear h
      (marked_front a.targets (mem_biUnion.mpr ⟨_,hi,hr⟩))
  have eq : g = q := (mem_insert.mp hg).resolve_right fun h => disjoint_left.mp a.disjoint hu
    (mem_singleton.mp h ▸ a.last)
  subst g
  have hi' := (mem_sdiff.mp (a.targets hi)).1
  have ht₀ : D.Twins i q t := ⟨hr,ht',ne_of_mem_of_not_mem hu (a.outside_inputs (a.top ht))⟩
  obtain ⟨b,_,hp⟩ := a.pair hi' ht₀
  obtain ⟨_,hc⟩ := a.other hi' ht₀ hp
  obtain ⟨_,hv⟩ := a.successor hi' ht₀ hp he
  obtain ⟨_,h₀⟩ := a.two (safe_front (a.fresh (a.top ht))).clear.mass ht' ht (by simp)
  rw [h₀.bit hc] at h₀
  obtain ⟨r,hr,s,hs,ne,c,hv'⟩ := a.pair_at a.last
  rw [hv'.bit hv] at hv'
  by_cases e : r = q
  · exact a.halt hi' ht₀ he hv'.swap (by subst r;exact ne.symm)
      (.inl rfl) (.inl rfl) (.inl rfl) h₀
  exact a.halt hi' ht₀ he hv' e (.inl rfl) (.inl rfl) (.inl rfl) h₀

end Tip

end QGCT.Quantum.Residual.Frame
