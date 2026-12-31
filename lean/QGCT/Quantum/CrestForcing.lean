module

public import QGCT.Quantum.CrestGeometry

/-!
# A polarity change leaves just one subsequent use
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b : Bool} {Y : Finset (Fin C.size)} {r s t : Fin C.size}

open scoped Classical

namespace Join

private lemma absorb (b x y t : Bool) :
    operation (!b) x (operation b t (operation (!b) (operation b x y) b)) = x := by
  cases b <;> cases x <;> simp [operation]

variable (J : D.Join k P X Y i j g r h s q b)

include J

lemma forced_away (ha : D.Pair u b (.gate q) p) : r ∉ D.exits u := by
  intro hr
  obtain ⟨t,hp⟩ := J.incoming
  obtain ⟨w,hw⟩ := J.other
  obtain ⟨_,hv⟩ := J.toRules.other J.left J.first hp
  obtain ⟨_,hret⟩ := J.toRules.two (safe_reader J.left J.first.second).clear.mass
    J.first.second hr (by simp)
  rw [hret.bit hv] at hret
  have hf := hw.force J.toRules (D.raw P b (mem_singleton_self j))
  have he := (((Holds.join hf (hp.value J.toRules {j} b)).join
    (J.site.value J.toRules {j} b)).join (ha.swap.value J.toRules {j} b)).join
      (hret.value J.toRules {j} b)
  have hs : D.Saved P {j} b r := by
    refine Saved.copy J.first.second (he.map ?_) (by decide)
    intro x hx
    obtain ⟨⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩,e₅⟩ := hx
    change sig C h x = b at e₁
    change sig C q x = operation (!b) (sig C g x) (sig C h x) at e₃
    change sig C u x = operation b (traceAt C x p) (sig C q x) at e₄
    change sig C r x = operation (!b) _ (sig C u x) at e₅
    rw [e₅,e₄,e₃,e₁,e₂,absorb]
  have hm := hs.mem (safe_reader J.left J.first.second).clear
  rw [J.toRules.receipt J.right J.second J.site.right hf] at hm
  simp [J.rh,J.rs,J.qr.symm] at hm

lemma forced_receipt (hp : D.Pair u b (.gate q) p) (hv : v ∈ D.exits u) :
    D.paid P Y {i,j} b = {v,u,g,r,h,s,q} := by
  have hu := hp.left
  have hx : Disjoint X {i,j} := by simp [unassigned J.left,unassigned J.right]
  have hn : v ∉ ({u,g,r,h,s,q} : Finset _) := by
    have hl := exit_lt hv
    have hq := (exit_lt hu).trans hl
    simp [hl.ne',hq.ne',((exit_lt J.site.left).trans hq).ne',
      ((exit_lt J.site.right).trans hq).ne',ne_of_mem_of_not_mem hv (J.forced_away hp),
      ne_of_mem_of_not_mem hv (J.swap.forced_away hp)]
  have hh : {v,u,g,r,h,s,q} ⊆ D.paid P Y {i,j} b := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨J.toRules.earn ((J.safe.step hu).step hv).clear hv (hp.force J.toRules J.fixed)
      (by decide),J.payment hu,
      J.toRules.direct (safe_reader J.left J.first.first).clear J.first.first (by simp) b,
      J.toRules.direct (safe_reader J.left J.first.second).clear J.first.second (by simp) b,
      J.toRules.direct (safe_reader J.right J.second.first).clear J.second.first (by simp) b,
      J.toRules.direct (safe_reader J.right J.second.second).clear J.second.second (by simp) b,
      (Saved.fixed J.fixed (by decide)).mem J.safe.clear⟩
  apply (eq_of_subset_of_card_le hh _).symm
  have hc : ({v,u,g,r,h,s,q} : Finset _).card = 7 := by
    rw [card_insert_of_notMem hn,card_insert_of_notMem (J.outside_initial hu)]
    simp [J.first.ne,J.second.ne,J.gj,J.gs,J.rh,J.rs,(exit_lt J.site.left).ne,
      (exit_lt J.site.right).ne,J.qr.symm,J.swap.qr.symm]
  rcases J.toRules.limit (insert_subset (active_selected J.left) (singleton_subset_iff.mpr
    (active_selected J.right))) hx card_le_two b with h|h
  · have := card_pair J.ne
    omega
  simp [h]

lemma forced_private (hp : D.Pair u b (.gate q) p) (hv : v ∈ D.exits u) :
    D.exits u = {v} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hv)
  intro t ht
  have he := J.toRules.earn ((J.safe.step hp.left).step ht).clear ht
    (hp.force J.toRules J.fixed) (by decide)
  rw [J.forced_receipt hp hv] at he
  have hl := exit_lt ht
  have hq := (exit_lt hp.left).trans hl
  simpa [hl.ne',hq.ne',((exit_lt J.site.left).trans hq).ne',
    ((exit_lt J.site.right).trans hq).ne',ne_of_mem_of_not_mem ht (J.forced_away hp),
    ne_of_mem_of_not_mem ht (J.swap.forced_away hp)] using he

lemma forced_only (hp : D.Pair u b (.gate q) p) (hv : v ∈ D.exits u)
    (hn : v ∉ D.exits q) : D.exits q = {u} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hp.left)
  intro t ht
  have h := J.payment ht
  rw [J.forced_receipt hp hv] at h
  exact mem_singleton.mpr ((mem_insert.mp ((mem_insert.mp h).resolve_left
    (ne_of_mem_of_not_mem ht hn))).resolve_right (J.outside_initial ht))

end Join

end QGCT.Quantum.Residual.Frame
