module

public import QGCT.Quantum.CrestPruneTail

/-!
# Choosing the three controls that force the entire chain
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {z : BitString n} {g h q u v : Fin C.size}
    {w : Wire n C.size} {b c : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d : ℕ}
    {U V : Finset (Fin C.size)} {r s t l : Fin C.size} {α : Fin n}

open scoped Classical

lemma Basin.labels_differ (a : D.Basin k P X Y U V)
    (hg : g ∈ U) (ht : t ∈ U)
    (hi : i ∈ D.selected k X Y) (hr : D.Twins i g r) (hl : D.Twins α t l)
    (h₁ : q ∈ D.exits g) (h₂ : v ∈ D.exits t) (hne : q ≠ v) : i ≠ α := by
  rintro rfl
  have eq := a.unique_leaf i (double_of_twins hi hr) _ hg _ ht hr.first hl.first
  subst t
  rw [a.only_exit hi hr h₁] at h₂
  exact hne (mem_singleton.mp h₂).symm

lemma Root.triple (a : D.Root k P X Y U q b)
    (hr : D.Basin k P X Y U V) (ha : D.Arm k X Y U u v b) (hne : q ≠ v) :
    ∃ T ⊆ D.doubles k X Y, T.card = 3 ∧
      (∀ i ∈ T, ∃ g ∈ U, ∃ w, D.Pair g b (.input i) w ∧ (q ∈ D.exits g ∨ v ∈ D.exits g)) ∧
      D.FixedAt P T b 3 (.gate q) b ∧
      ∃ g, D.FixedAt P T b 1 (.gate g) b ∧ D.Pair v (!b) (.gate g) (.gate u) := by
  obtain ⟨i,j,g,r,h,s,hg,hh,J⟩ := a
  obtain ⟨α,t,l,ht,hα,hl,⟨w,hp⟩,hv⟩ := ha
  have hi := hr.labels_differ hg ht J.left J.first hl J.site.left hv.left hne
  have hj := hr.labels_differ hh ht J.right J.second hl J.site.right hv.left hne
  let T := triad i j α
  refine ⟨T,insert_subset (double_of_twins J.left J.first) (insert_subset
    (double_of_twins J.right J.second) (singleton_subset_iff.mpr (double_of_twins hα hl))),
    by simp [T,triad,J.ne,hi,hj],?_,J.fixed.spread (by simp [T,triad]),t,
    hp.force J.toRules (D.raw _ _ (by simp [T,triad])),hv⟩
  intro z hz
  simp only [T,triad,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨g,hg,_,J.incoming.choose_spec,Or.inl J.site.left⟩
  · exact ⟨h,hh,_,J.other.choose_spec,Or.inl J.site.right⟩
  exact ⟨t,ht,_,hp,Or.inr hv.left⟩

lemma Small.mixed (a : D.Small k P X Y U {q,u,v})
    (hr : D.Regular k (8*P) X Y) (hqu : q < u) (huv : u < v)
    (hq : D.Root k P X Y U q b) (hu : D.Arm k X Y U q u c)
    {d : Bool} (hv : D.Arm k X Y U u v d)
    (ht : T ⊆ D.doubles k X Y) (hc : T.card = 3)
    (he : ∀ i ∈ T, ∃ g ∈ U, ∃ w, D.Pair g b (.input i) w)
    (hq' : D.FixedAt P T b 3 (.gate q) b)
    (hu' : D.FixedAt P T b 5 (.gate u) b)
    (hv' : D.FixedAt P T b 7 (.gate v) b)
    (hn : ∀ g ∈ D.exits u, g ≠ v → g ∉ D.marks T) : False := by
  apply Mixed.impossible (D:=D) (k:=k) (P:=P) (X:=X) (Y:=Y) (T:=T) (b:=b)
    (U:=U) (q:=q) (u:=u) (v:=v)
  refine ⟨a.toFortified,hr,hqu,huv,hv.after,ht,hc,he,?_,?_,hn,a.middle,
    a.closed u (by simp),a.top_direct hqu huv,a.top_clear hqu huv⟩
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact hq.safe.clear
    · exact hu.safe.clear
    exact hv.safe.clear
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl
  · exact Holds.weaken hq' (by decide)
  · exact Holds.weaken hu' (by decide)
  exact hv'

end QGCT.Quantum.Residual.Frame
