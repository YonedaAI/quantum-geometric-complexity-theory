module

public import QGCT.Quantum.RidgeBend

/-!
# Both first merges must have the same incoming polarity
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ} {U V : Finset (Fin C.size)}
    {r s t : Fin C.size}

open scoped Classical

variable {d' j' : Bool}

variable {F : Finset (Fin C.size)}

namespace Bases

variable (a : D.Bases k P X Y U V q u s v b c)

include a

lemma before_color (hr : D.Regular k (8*P) X Y)
    (hp : D.Pair v j' (.gate u) (.gate s)) (hs : D.Arm k X Y U q s d') :
    j' = !b := by
  apply Bool.eq_not_of_ne
  intro e
  subst j'
  obtain ⟨_,_,_,_,_,_,_,_,J⟩ := a.left
  obtain ⟨t,_,hp'⟩ := hs.pair
  have hd : d' = b := by
    by_contra hn
    rw [Bool.eq_not_of_ne hn,Bool.not_not] at hp'
    exact J.no_two_forced hp' hp.swap a.toRegular
  subst d'
  obtain ⟨T,ht,hc,he,h₁,g,hg,hg'⟩ := a.left.triple a.toBasin hs a.qs
  have h₂ := hg'.constant a.toRules hg h₁
  have h₃ := hp.swap.force a.toRules h₂
  refine a.bend hr a.hq a.hs a.hv (a.top_merge hp hs) (exit_lt hs.after) hp.right
    (fun _ h hh => (a.later a.hs h hh).resolve_left (exit_lt h).ne') ht hc ?_
    h₁ h₂ (Holds.weaken h₃ (by decide)) ?_
  · intro i hi
    obtain ⟨t,ht',w,hw,_⟩ := he _ hi
    exact ⟨t,ht',w,hw⟩
  intro r hr' _ h
  obtain ⟨i,hi,hr''⟩ := mem_biUnion.mp h
  obtain ⟨t,_,_,ht',ha⟩ := he _ hi
  have hn : t ≠ r := by
    have hl := exit_lt hr'
    rcases ha with h|h
    · exact (((exit_lt h).trans (exit_lt hs.after)).trans hl).ne
    exact ((exit_lt h).trans hl).ne
  exact a.left.prevent a.toBasin hg'.swap (.inl (by simp)) (ht hi)
    ⟨ht'.left,hr'',hn⟩ ha hr'

lemma top_sister (hp : D.Pair v j' (.gate u) (.gate q)) (hs : D.Arm k X Y U q s d') :
    ∀ g ∈ V, g ≤ v := by
  have h₁ := exit_lt hp.left
  have h₂ := exit_lt hp.right
  have h₃ := exit_lt hs.after
  have h₄ : s ≤ v := by
    by_contra! hn
    have hm (g) (hg : g ∈ V) : g ≤ s := by
      simp only [a.cover,mem_insert,mem_singleton] at hg
      rcases hg with rfl|rfl|rfl|rfl <;> omega
    obtain ⟨_,_,_,_,_,_,_,_,J⟩ := a.left
    obtain ⟨_,_,_,_,hi,hj,hb,hu⟩ := hs
    exact a.open_up ⟨a.toRegular,J,hi,hj,hb,hu,fun _ hu hh => hm _ (a.closed _ a.hq _ hu hh),
      a.terminals a.hs hm⟩
  intro g hg
  simp only [a.cover,mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl <;> omega

lemma root_color (hr : D.Regular k (8*P) X Y) : c = b := by
  have h {d'} (e : D.Arm k X Y U q s d') : c = b := by
    obtain ⟨j,h|h⟩ := a.before_merge e
    · have hh := a.terminals a.hv (a.top_sister h e)
      simpa using (a.right.terminal a.toRegular h hh).symm.trans
        (a.left.terminal a.toRegular h.swap hh)
    have hh := a.terminals a.hv (a.top_merge h e)
    simpa using (a.right.terminal a.toRegular h hh).symm.trans (a.before_color hr h e)
  rcases a.pivot with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩
  · obtain ⟨_,hp⟩ := a.after_merge e
    simpa using (a.swap.after_color hr hp.swap e).symm.trans (a.after_color hr hp e)
  · exact h e
  obtain ⟨j,h|h⟩ := a.swap.before_merge e
  · have hh := a.terminals a.hv (a.swap.top_sister h e)
    simpa using (a.right.terminal a.toRegular h.swap hh).symm.trans
      (a.left.terminal a.toRegular h hh)
  have hh := a.terminals a.hv (a.swap.top_merge h e)
  simpa using (a.swap.before_color hr h e).symm.trans (a.left.terminal a.toRegular h hh)

end Bases

end QGCT.Quantum.Residual.Frame
