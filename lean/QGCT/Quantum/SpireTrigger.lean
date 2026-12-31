module

public import QGCT.Quantum.SpireDownstream

/-!
# Existence of a downstream reader with the opposite polarity
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {r s t l : Fin C.size} {W : Finset (Fin C.size)} {α β : Fin n}

open scoped Classical

namespace Fork

variable (a : D.Fork k P X Y i j α g r h s t l q u b b)

include a

theorem trigger (ha : D.exhausted P X Y) (hn : l ∉ D.exits u)
    (hc : (D.exits u).card ≤ 3) (hq : 3 ≤ (D.exits u).card → D.exits q = {u}) :
    ∃ v ∈ D.exits u, ∃ β, D.Pair v b (.input β) (.gate u) := by
  by_contra! h
  have choose (v) (hv : v ∈ D.exits u) :
      ∃ β ∈ D.doubles k X Y, D.Pair v (!b) (.input β) (.gate u) := by
    obtain ⟨β,hβ,w,hw⟩ := front (a.last hv)
    obtain ⟨c,hc⟩ := a.two (a.safe.step hv).clear.mass hw.first hv (by simp)
    have hn : c ≠ b := fun e => h _ hv β (e ▸ hc)
    have he : c = !b := by cases c <;> cases b <;> simp_all
    exact ⟨β,double_of_twins hβ hw,he ▸ hc⟩
  let _ : Nonempty (Fin n) := ⟨α⟩
  choose! f hf hp using choose
  let T := (D.exits u).image f
  have ht : T ⊆ D.doubles k X Y := image_subset_iff.mpr hf
  have hα : α ∉ T := by
    intro he
    obtain ⟨v,hv,e⟩ := mem_image.mp he
    have hr := (hp _ hv).left
    rw [e,a.toRules.twins a.upper a.third] at hr
    have lt := (exit_lt a.apex.left).trans (exit_lt hv)
    exact hn ((mem_singleton.mp ((mem_insert.mp hr).resolve_left lt.ne')) ▸ hv)
  have hD : D.Driven k P X Y T (!b) u := by
    refine ⟨a.toRegular,ht,?_,?_⟩
    · exact fun _ hv => mem_biUnion.mpr ⟨_,mem_image_of_mem _ hv,(hp _ hv).left⟩
    exact fun _ hv => (hp _ hv).force a.toRules (D.raw _ _ (mem_image_of_mem _ hv))
  have h₁ := independent.absent a.toRegular.independent ht a.upper a.third hα
  have h₂ : q ∉ D.marks T := fun e =>
    (mem_sdiff.mp a.bottom.remaining).2 (marked_front ht e)
  have h₃ := (safe_reader a.upper a.third.first).clear
  have h₄ := a.only_exit a.upper a.third a.apex.left
  by_cases he : 3 ≤ (D.exits u).card
  · refine hD.prune (W:={t,q}) ha a.safe.clear a.top_rest ?_ ?_ card_image_le hc ?_
    · intro g hg
      rcases mem_insert.mp hg with rfl|hg
      · exact ⟨h₃,h₄⟩
      obtain rfl := mem_singleton.mp hg
      exact ⟨a.bottom.safe.clear,hq he⟩
    · simp [disjoint_insert_right,h₁,h₂]
    have ne : t ≠ q := fun e => (mem_sdiff.mp a.bottom.remaining).2 (e ▸ a.upper_front)
    simpa [ne] using hc
  exact hD.prune (W:={t}) ha a.safe.clear a.top_rest
    (fun _ h => mem_singleton.mp h ▸ ⟨h₃,h₄⟩)
    (disjoint_singleton_right.mpr h₁) card_image_le hc (by rw [card_singleton];omega)

end Fork

end QGCT.Quantum.Residual.Frame
