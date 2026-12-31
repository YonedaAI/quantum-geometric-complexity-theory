module

public import QGCT.Quantum.RidgeMatch

/-!
# Every homogeneous site descends from some first merge
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {U V : Finset (Fin C.size)}
    {r t : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- A path of at most three merges, padded by reflexive steps. -/
def BelowRoot (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y U V : Finset (Fin C.size)) (b : Bool) (q t : Fin C.size) :=
  q ∈ V ∧ D.Root k P X Y U q b ∧ ∃ u v, D.Conducts (!b) q u ∧
    D.Conducts (!b) u v ∧ D.Conducts (!b) v t

lemma BelowRoot.le (a : D.BelowRoot k P X Y U V b q t) : q ≤ t := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := a
  exact h₁.before.trans (h₂.before.trans h₃.before)

namespace Five

variable (a : D.Five k P X Y U V)

include a

lemma lower_step (hs : Basin.homogeneous D V b) (hv : v ∈ V) :
    D.Root k P X Y U v b ∨ ∃ u ∈ V, u < v ∧ D.Conducts (!b) u v := by
  obtain ⟨p,w,hp⟩ := hs _ hv
  rcases eq_empty_or_nonempty (D.contacts V v) with he|⟨u,hu⟩
  · obtain ⟨c,hc⟩ := a.root hv (card_eq_zero.mpr he)
    obtain ⟨_,_,h₁⟩ := hc.color
    have : c = b := by simpa using h₁.bit hp
    exact Or.inl (this ▸ hc)
  obtain ⟨hu,hh⟩ := mem_filter.mp hu
  have hr : v ∈ D.exits u := mem_filter.mpr ⟨(mem_sdiff.mp (a.middle hv)).1,hh⟩
  refine Or.inr ⟨u,hu,exit_lt hr,.inr ?_⟩
  rw [hp.deps] at hh
  rcases mem_insert.mp hh with h|h
  · exact ⟨_,h.symm ▸ hp⟩
  exact ⟨_,(mem_singleton.mp h).symm ▸ hp.swap⟩

lemma ancestor (hs : Basin.homogeneous D V b) (ht : t ∈ V) :
    ∃ q, D.BelowRoot k P X Y U V b q t := by
  rcases a.lower_step hs ht with h|⟨v,hv,hvt,ht'⟩
  · exact ⟨_,ht,h,t,t,.inl rfl,.inl rfl,.inl rfl⟩
  rcases a.lower_step hs hv with h|⟨u,hu,huv,hv'⟩
  · exact ⟨_,hv,h,v,v,.inl rfl,.inl rfl,ht'⟩
  rcases a.lower_step hs hu with h|⟨q,hq,hqu,hu'⟩
  · exact ⟨_,hu,h,u,v,.inl rfl,hv',ht'⟩
  rcases a.lower_step hs hq with h|⟨r,hr,hrq,_⟩
  · exact ⟨_,hq,h,u,v,hu',hv',ht'⟩
  have := a.count ht
  have := prior_count hv hvt
  have := prior_count hu huv
  have := prior_count hq hqu
  have := prior_count hr hrq
  omega

end Five

lemma Pent.prevent (a : D.Pent k P X Y T b U V F)
    (h : D.BelowRoot k P X Y U V b q t) (hi : i ∈ T)
    (ht : D.Twins i g r) (he : q ∈ D.exits g)
    (hr : r ∈ F ∩ D.marks T) (hh : r ∈ D.exits t) : False := by
  have hs := (mem_sdiff.mp (a.targets hi)).1
  obtain ⟨_,hp⟩ := a.two (safe_reader hs ht.second).clear.mass ht.second hh (by simp)
  obtain ⟨_,_,he'⟩ := a.returned hr
  rw [hp.bit he'] at hp
  obtain ⟨_,ha,u,v,h₁,h₂,h₃⟩ := h
  obtain ⟨_,_,g',_,_,_,_,_,J⟩ := ha
  by_cases hn : g' = g
  · exact a.halt hs ht he J.site.swap (hn ▸ J.gj.symm) h₁ h₂ h₃ hp
  exact a.halt hs ht he J.site hn h₁ h₂ h₃ hp

end QGCT.Quantum.Residual.Frame
