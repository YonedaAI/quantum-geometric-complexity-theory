module

public import QGCT.Quantum.RidgeRooted

/-!
# Transferring the three-label obstruction to a longer chain
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r s t : Fin C.size}

open scoped Classical

namespace Five

variable (a : D.Five k P X Y U V)

include a

theorem bend (hr : D.Regular k (8*P) X Y)
    (hq : q ∈ V) (hu : u ∈ V) (hv : v ∈ V)
    (hm : ∀ g ∈ V, g ≤ v) (hqu : q < u) (huv : v ∈ D.exits u)
    (hrest : ∀ r ∈ D.exits u, r ∈ D.rest k X Y → r = v)
    (ht : T ⊆ D.doubles k X Y) (hc : T.card = 3)
    (he : ∀ i ∈ T, ∃ g ∈ U, ∃ w, D.Pair g b (.input i) w)
    (hq' : D.FixedAt P T b 3 (.gate q) b)
    (hu' : D.FixedAt P T b 5 (.gate u) b)
    (hv' : D.FixedAt P T b 7 (.gate v) b)
    (hn : ∀ g ∈ D.exits u, g ≠ v → g ∉ D.marks T) : False := by
  have hh : ({q,u,v} : Finset _) ⊆ V :=
    insert_subset hq (insert_subset hu (singleton_subset_iff.mpr hv))
  apply Mixed.impossible (D:=D) (k:=k) (P:=P) (X:=X) (Y:=Y) (T:=T) (b:=b)
    (U:=U) (q:=q) (u:=u) (v:=v)
  refine ⟨a.toFortified,hr,hqu,exit_lt huv,huv,ht,hc,he,fun _ h => a.clear (hh h),?_,hn,
    hh.trans a.middle,?_,a.terminals hv hm,?_⟩
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact Holds.weaken hq' (by decide)
    · exact Holds.weaken hu' (by decide)
    exact hv'
  · exact fun r hr hh => by simp [hrest _ hr hh]
  exact disjoint_right.mpr fun _ hg h => (a.early hm hg).not_ge (exit_lt h).le

end Five

variable {d' j' : Bool}

variable {F : Finset (Fin C.size)}

namespace Bases

variable (a : D.Bases k P X Y U V q u s v b c)

include a

lemma later (hr : r ∈ V) (he : t ∈ D.exits r) (ht : t ∈ D.rest k X Y) :
    t = s ∨ t = v := by
  have h := a.closed _ hr _ he ht
  simp only [a.cover,mem_insert,mem_singleton] at h
  exact (h.resolve_left (fun e => a.left.clean a.toBasin hr (e ▸ he))).resolve_left
    (fun e => a.right.clean a.toBasin hr (e ▸ he))

lemma top_arm (hp : D.Pair v j' (.gate q) (.gate u)) (hs : D.Arm k X Y U v s d') :
    ∀ g ∈ V, g ≤ s := by
  have h₁ := exit_lt hp.left
  have h₂ := exit_lt hp.right
  have h₃ := exit_lt hs.after
  intro g hg
  simp only [a.cover,mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl <;> omega

lemma top_merge (hp : D.Pair v j' (.gate u) (.gate s)) (hs : D.Arm k X Y U q s d') :
    ∀ g ∈ V, g ≤ v := by
  have h₁ := exit_lt hp.left
  have h₂ := exit_lt hp.right
  have h₃ := exit_lt hs.after
  intro g hg
  simp only [a.cover,mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl <;> omega

lemma after_color (hr : D.Regular k (8*P) X Y)
    (hp : D.Pair v j' (.gate q) (.gate u)) (hs : D.Arm k X Y U v s d') :
    j' = !b := by
  apply Bool.eq_not_of_ne
  intro e
  subst j'
  obtain ⟨_,_,_,_,_,_,_,_,J⟩ := a.left
  obtain ⟨t,_,hp'⟩ := hs.pair
  have hd : d' = b := by
    by_contra hn
    rw [Bool.eq_not_of_ne hn,Bool.not_not] at hp'
    exact J.no_two_forced hp hp' a.toRegular
  subst d'
  obtain ⟨T,ht,hc,he,h₁,g,hg,hg'⟩ := a.left.triple a.toBasin hs a.qs
  have h₂ := hp.force a.toRules h₁
  have h₃ := hg'.constant a.toRules hg h₂
  refine a.bend hr a.hq a.hv a.hs (a.top_arm hp hs) (exit_lt hp.left) hs.after
    (fun _ h hh => (a.later a.hv h hh).resolve_right (exit_lt h).ne') ht hc ?_
    h₁ (Holds.weaken h₂ (by decide)) (Holds.weaken h₃ (by decide)) ?_
  · intro i hi
    obtain ⟨t,ht',w,hw,_⟩ := he _ hi
    exact ⟨t,ht',w,hw⟩
  intro r hh ne
  rw [J.forced_private hp hs.after] at hh
  exact (ne (mem_singleton.mp hh)).elim

end Bases

end QGCT.Quantum.Residual.Frame
