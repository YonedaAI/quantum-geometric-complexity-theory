module

public import QGCT.Quantum.CrestBase

/-!
# Two balanced merges or a chain of length three
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {b c : Bool} {Y : Finset (Fin C.size)} {d : ℕ}
    {U V : Finset (Fin C.size)} {r t : Fin C.size}

open scoped Classical

namespace Small

variable (a : D.Small k P X Y U V)

include a

lemma terminal (hv : v ∈ V) (hm : ∀ g ∈ V, g ≤ v) :
    D.exits v ⊆ D.frontline k X Y := by
  intro g hg
  by_contra hn
  exact (exit_lt hg).not_ge (hm _ (a.closed _ hv _ hg (mem_sdiff.mpr ⟨live_exit hg,hn⟩)))

lemma no_final_root (hr : D.Root k P X Y U v b) (hm : ∀ g ∈ V, g ≤ v) : False := by
  obtain ⟨_,_,_,_,_,_,hg,hh,h⟩ := hr
  obtain ⟨t,ht,he⟩ := a.merged h.remaining (a.direct hg) (a.direct hh) h.gj
    (feeds h.site.left) (feeds h.site.right)
  have hv := a.users _ hg h.site.left
  exact (mem_sdiff.mp ht).2 (a.terminal hv hm (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,he⟩))

lemma no_final_arm (hr : D.Root k P X Y U q b) (he : D.Arm k X Y U q v c)
    (hm : ∀ g ∈ V, g ≤ v) : False := by
  obtain ⟨_,_,_,_,_,_,hg,_,h⟩ := hr
  obtain ⟨_,_,_,ht,hi,hj,hs,hp⟩ := he
  have hq := a.users _ hg h.site.left
  have hv := a.users _ ht hp.left
  exact a.open_up ⟨a.toRegular,h,hi,hj,hs,hp,fun _ hu hh => hm _ (a.closed _ hq _ hu hh),
    a.terminal hv hm⟩

lemma before (hv : v ∈ V) (hg : g ∈ D.contacts V v) : g < v :=
  exit_lt (mem_filter.mpr ⟨(mem_sdiff.mp (a.middle hv)).1,(mem_filter.mp hg).2⟩)

theorem geometry : ∃ q u v b, V = {q,u,v} ∧ q < u ∧ u < v ∧ D.Root k P X Y U q b ∧
    ((∃ c d : Bool, D.Root k P X Y U u c ∧ D.Pair v d (.gate q) (.gate u)) ∨
      ∃ c d : Bool, D.Arm k X Y U q u c ∧ D.Arm k X Y U u v d) := by
  obtain ⟨q,u,v,hV,hqu,huv⟩ := a.ordered
  have hqv := hqu.trans huv
  have hq : q ∈ V := by simp [hV]
  have hu : u ∈ V := by simp [hV]
  have hv : v ∈ V := by simp [hV]
  have hm (g) (hg : g ∈ V) : g ≤ v := by
    simp only [hV,mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl <;> omega
  have h₁ : (D.contacts V q).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro g hg
    have ht := a.before hq hg
    have h := (mem_filter.mp hg).1
    simp only [hV,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> omega
  obtain ⟨b,hb⟩ := a.root hq h₁
  refine ⟨q,u,v,b,hV,hqu,huv,hb,?_⟩
  have h₂ : (D.contacts V u).card + (D.contacts V v).card = 2 := by
    have ht := a.two
    unfold edges at ht
    rw [show (∑ g ∈ V, (D.contacts V g).card) =
      (∑ g ∈ ({q,u,v} : Finset _), (D.contacts V g).card) from by rw [← hV]] at ht
    rw [sum_insert (by simp [hqu.ne,hqv.ne]),sum_insert (by simp [huv.ne]),
      sum_singleton,h₁,zero_add] at ht
    exact ht
  have h₃ : (D.contacts V v).card ≠ 0 := by
    intro h
    obtain ⟨_,hr⟩ := a.root hv h
    exact a.no_final_root hr hm
  by_cases hh : (D.contacts V u).card = 0
  · left
    obtain ⟨c,hc⟩ := a.root hu hh
    have he : D.contacts V v = {q,u} := by
      apply eq_of_subset_of_card_le _ (card_le_two.trans (by omega))
      intro g hg
      have ht := (mem_filter.mp hg).1
      rw [hV] at ht
      simpa [(a.before hv hg).ne] using ht
    have hl := (mem_sdiff.mp (a.middle hv)).1
    have e₁ : v ∈ D.exits q := mem_filter.mpr ⟨hl,(mem_filter.mp
      (show q ∈ D.contacts V v by simp [he])).2⟩
    have e₂ : v ∈ D.exits u := mem_filter.mpr ⟨hl,(mem_filter.mp
      (show u ∈ D.contacts V v by simp [he])).2⟩
    obtain ⟨d,hd⟩ := a.toRules.two (hb.safe.step e₁).clear.mass e₁ e₂
      (fun h => hqu.ne (Wire.gate.inj h.symm))
    exact ⟨_,_,hc,hd⟩
  right
  obtain ⟨t,ht,c,hc⟩ := a.arm hu (by omega)
  obtain ⟨r,hr,d,hd⟩ := a.arm hv (by omega)
  have he : t = q := by
    have := exit_lt hc.after
    simp only [hV,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> omega
  subst t
  have he : r = u := by
    have := exit_lt hd.after
    simp only [hV,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact (a.no_final_arm hb hd hm).elim
    · rfl
    omega
  subst r
  exact ⟨c,d,hc,hd⟩

end Small

end QGCT.Quantum.Residual.Frame
