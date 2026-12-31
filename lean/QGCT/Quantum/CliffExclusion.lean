module

public import QGCT.Quantum.CliffSurvive

/-!
# Assigning the third control and releasing an earlier gate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {x : BitString n} {g h q u v : Fin C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r s t l : Fin C.size} {α : Fin n} {a₁ : Fin C.size} {F : Finset (Fin C.size)}

open scoped Classical

variable {E : Frame C A π} {R R' : Finset (Fin n)}
variable {J J' : Finset (Fin C.size)}

namespace Trident

variable (a : D.Trident k P X Y T U V F v i j α g h l q u r s t b)

include a

lemma discounted (hg : a₁ ∈ ({r,s,t} : Finset _)) :
    D.Discount P {α} (fun _ => b) {r} a₁ := by
  have hf := a.force.force a.toRules (D.raw P b (mem_singleton_self α))
  by_cases he : a₁ = r
  · subst a₁
    obtain ⟨R,hR,hr,h⟩ := Holds.weaken hf (by decide : 0+1 ≤ 12)
    exact ⟨_,Light.fixed b,empty_subset _,fun _ => rfl,R,hR,hr,{α},le_rfl,
      (card_singleton _).le,fun x px hx ht => (h x px hx ht).symm⟩
  have hu : a₁ ∈ D.paid P Y {α} b := by
    rw [a.receipt a.raw a.fork a.following hf]
    exact hg
  obtain ⟨f,hf,hd,R,hR,hr,h⟩ := (mem_filter.mp hu).2.2
  exact ⟨f,hf,hd,fun e => (he (mem_singleton.mp e)).elim,R,hR,hr,{α},le_rfl,
    (card_singleton _).le,h⟩

def probe (a : D.Trident k P X Y T U V F v i j α g h l q u r s t b) :
    D.Probe k P {i} where
  assigned := {α}
  kept := {i,j}
  paid := {r,s,t}
  reserve := {l,h,q,u}
  disable := {r}
  bits := fun _ => b
  label := fun _ => j
  gate := fun _ => l
  active := union_subset (singleton_subset_iff.mpr (active_selected a.raw))
    (insert_subset (active_selected a.self_label) (singleton_subset_iff.mpr (active_selected a.exit_label)))
  apart := a.separates
  clear := a.apart
  kills := by simp
  charge := fun _ e => (a.permissions e).mass
  retain := by simp
  bolts := by simp
  spare := by simpa using (card_le_two (a:=i) (b:=j))
  fee := by
    rw [card_singleton,mul_one]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)) _)
  price := by simp
  gain := by
    have h : s ≠ t := fun e => a.separate a.raw a.fork.first a.fork.second (e.symm ▸ a.following)
    simp [a.fork.ne,h,(exit_lt a.following).ne]
  edits := fun _ h => a.discounted h
  later := by
    intro E e
    refine ⟨?_,by simp,by simp⟩
    intro j hj
    rw [mem_singleton.mp hj]
    exact a.survives e

lemma forbidden (hn : D.NoProbe k P X Y) : False := by
  apply hn i a.probe
  · change Disjoint X (({α} : Finset _) ∪ {i,j})
    simp [selected_avoids a.raw,selected_avoids a.self_label,selected_avoids a.exit_label]
  exact disjoint_union_right.mpr ⟨disjoint_right.mpr fun _ h => (a.permissions h).free,
    disjoint_right.mpr fun _ h => (a.locked h).free⟩

end Trident

theorem Six.impossible (a : D.Six k P X Y T U V F)
    (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (hex : D.ExcludesUniform k P X Y) (hn : D.NoProbe k P X Y) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := a.triple hr hk hP hex
  exact h.forbidden hn

end QGCT.Quantum.Residual.Frame
