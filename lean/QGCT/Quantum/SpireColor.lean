module

public import QGCT.Quantum.SpireFork

/-!
# A change of polarity forces an eighth payment
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y H : Finset (Fin C.size)} {r s t l : Fin C.size}
    {α : Fin n}

open scoped Classical

namespace Fork

private lemma absorb (b x y t : Bool) :
    operation (!b) x (operation b t (operation (!b) (operation b x y) b)) = x := by
  cases b <;> cases x <;> simp [operation]

variable (a : D.Fork k P X Y i j α g r h s t l q u b (!b))

include a

lemma away : r ∉ D.exits u := by
  intro hr
  let J := a.bottom
  obtain ⟨p,hp⟩ := J.incoming
  obtain ⟨w,hw⟩ := J.other
  obtain ⟨_,hv⟩ := J.toRules.other J.left J.first hp
  obtain ⟨_,hret⟩ := J.toRules.two (safe_reader J.left J.first.second).clear.mass
    J.first.second hr (by simp)
  rw [hret.bit hv] at hret
  have hf := hw.force J.toRules (D.raw P b (mem_singleton_self j))
  have he := (((Holds.join hf (hp.value J.toRules {j} b)).join
    (J.site.value J.toRules {j} b)).join (a.apex.value J.toRules {j} b)).join
      (hret.value J.toRules {j} b)
  have hs : D.Saved P {j} b r := by
    refine Saved.copy J.first.second (he.map ?_) (by decide)
    intro x hx
    obtain ⟨⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩,e₅⟩ := hx
    change sig C h x = b at e₁
    change sig C q x = operation (!b) (sig C g x) (sig C h x) at e₃
    change sig C u x = operation (!!b) (sig C t x) (sig C q x) at e₄
    change sig C r x = operation (!b) _ (sig C u x) at e₅
    rw [e₅,e₄,Bool.not_not,e₃,e₁,e₂,absorb]
  have hm := hs.mem (safe_reader J.left J.first.second).clear
  rw [J.toRules.receipt J.right J.second J.site.right hf] at hm
  simp [J.rh,J.rs,J.qr.symm] at hm

lemma conflict : False := by
  let J := a.bottom
  have hp : D.Pair u b (.gate q) (.gate t) := by simpa using a.apex.swap
  have hf := hp.force J.toRules J.fixed
  have hs : ({i,j} : Finset (Fin n)).card ≤ 2 := card_le_two
  have hx : Disjoint X {i,j} := by simp [unassigned J.left,unassigned J.right]
  let H : Finset (Fin C.size) := {u,g,r,h,s,q}
  have hh : H ⊆ D.paid P Y {i,j} b := by
    unfold H
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨J.payment a.apex.right,
      J.toRules.direct (safe_reader J.left J.first.first).clear J.first.first (by simp) b,
      J.toRules.direct (safe_reader J.left J.first.second).clear J.first.second (by simp) b,
      J.toRules.direct (safe_reader J.right J.second.first).clear J.second.first (by simp) b,
      J.toRules.direct (safe_reader J.right J.second.second).clear J.second.second (by simp) b,
      (Saved.fixed J.fixed (by decide)).mem J.safe.clear⟩
  have hc : H.card = 6 := by
    unfold H
    rw [card_insert_of_notMem (J.outside_initial a.apex.right)]
    simp [J.first.ne,J.second.ne,J.gj,J.gs,J.rh,J.rs,(exit_lt J.site.left).ne,
      (exit_lt J.site.right).ne,J.qr.symm,J.swap.qr.symm]
  have he : H ∪ D.exits u ⊆ D.paid P Y {i,j} b :=
    union_subset hh (fun _ h => a.earn (a.safe.step h).clear h hf (by decide))
  have hd : Disjoint H (D.exits u) := by
    apply disjoint_right.mpr
    intro v hv
    have hl := exit_lt hv
    have hq := (exit_lt a.apex.right).trans hl
    simp [H,hl.ne',hq.ne',((exit_lt J.site.left).trans hq).ne',
      ((exit_lt J.site.right).trans hq).ne',ne_of_mem_of_not_mem hv a.away,
      ne_of_mem_of_not_mem hv a.swap.away]
  have h := card_le_card he
  rw [card_union_of_disjoint hd] at h
  have := a.exits
  rcases a.limit (insert_subset (active_selected J.left) (singleton_subset_iff.mpr
    (active_selected J.right))) hx hs b with h'|h'
  · omega
  rw [h',card_empty] at h
  omega

omit a in
lemma same (v : D.Fork k P X Y i j α g r h s t l q u b c) : c = b := by
  by_contra ne
  have h : c = !b := by cases c <;> cases b <;> simp_all
  subst c
  exact v.conflict

end Fork

end QGCT.Quantum.Residual.Frame
