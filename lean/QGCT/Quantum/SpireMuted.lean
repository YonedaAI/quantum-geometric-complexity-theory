module

public import QGCT.Quantum.SpireRails

/-!
# A locally pivotal target forces a merge to copy one operand
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q v : Fin C.size}
    {p w : Wire n C.size} {b : Bool} {e : ℕ} {r : Fin C.size}

open scoped Classical

lemma Pair.equation (h : D.Pair q b p w) (px : π x) (hx : Fixed x D.z (D.context q)) :
    sig C q x = operation b (traceAt C x p) (traceAt C x w) := by
  rw [sig,← D.explain _ (D.binary_subset h.binary) _ px hx]
  rcases h with h|h
  · rw [h,merge_eval]
  rw [h,merge_eval,merge_comm]

lemma Conducts.force (a : D.Conducts b g h) (px : π x)
    (hx : Fixed x D.z (D.context h)) (he : sig C g x = b) : sig C h x = b := by
  rcases a with rfl|⟨_,h⟩
  · exact he
  rw [h.equation px hx,show traceAt C x (.gate g) = b from he,merge_forces]

namespace Return

variable (a : D.Return k i q)

def pins (a : D.Return k i q) :=
  D.rails i ∪ (D.context q ∪ D.context a.top ∪ ((D.context a.middle ∪ D.context a.dest) ∪ D.context a.second))

include a

lemma free : Disjoint a.pins D.active :=
  disjoint_union_left.mpr ⟨D.rails_free _,disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨D.free _,D.free _⟩,
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨D.free _,D.free _⟩,D.free _⟩⟩⟩

lemma within (ha : D.aligned) : a.pins ⊆ A :=
  union_subset (rails_allowed ha _) (union_subset (union_subset (ha _) (ha _))
    (union_subset (union_subset (ha _) (ha _)) (ha _)))

lemma cost (h : D.Bound P) : a.pins.card ≤ 3*(k*P)+5*P :=
  (card_union_le _ _).trans (Nat.add_le_add (a.fee h)
    ((card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (h _) (h _)))
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add (h _) (h _))) (h _)))).trans (by omega))))

lemma late : q < a.second := by
  have h := exit_lt a.returns.right
  rcases a.endsite with e|e
  · exact e.ge.trans_lt h
  exact (a.crown.before.trans (a.next.before.trans e.before)).trans_lt h

lemma follows_after (hg : g ∈ D.readers (.input i)) (hh : h ∈ D.exits g) : q ≤ h := by
  rw [a.all] at hg
  rcases mem_insert.mp hg with rfl|he
  · rcases mem_insert.mp (a.followed hh) with rfl|he
    · exact le_rfl
    exact a.crown.before.trans_eq (mem_singleton.mp he).symm
  rw [mem_singleton.mp he] at hh
  exact (a.late.trans (exit_lt hh)).le

lemma blocked_signal (px : π x) (hx : Fixed x D.z a.pins) (he : sig C a.block x = a.bit) :
    sig C q x = a.bit ∧ sig C a.top x = a.bit ∧ sig C a.second x = a.bit := by
  have hq := a.core.equation px (fun _ h =>
    hx _ (mem_union_right _ (mem_union_left _ (mem_union_left _ h))))
  have hv := a.returns.swap.equation px (fun _ h =>
    hx _ (mem_union_right _ (mem_union_right _ (mem_union_right _ h))))
  rw [show traceAt C x (.gate a.block) = a.bit from he,merge_forces] at hq
  have hu := a.crown.force px (fun _ h =>
    hx _ (mem_union_right _ (mem_union_left _ (mem_union_right _ h)))) hq
  have hm := a.next.force px (fun _ h =>
    hx _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_union_left _ h))))) hu
  have h₃ : sig C a.dest x = a.bit := by
    rcases a.endsite with e|e
    · rw [e,hq]
    exact e.force px (fun _ h =>
      hx _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_union_right _ h))))) hm
  rw [show traceAt C x (.gate a.dest) = a.bit from h₃,merge_forces] at hv
  exact ⟨hq,hu,hv⟩

lemma reveal (px : π x) (py : π y) (hx : Fixed x D.z a.pins)
    (hv : Varies x y {i}) (he : sig C D.out x ≠ sig C D.out y) :
    sig C a.block x ≠ a.bit := by
  intro hh
  have hs : ({i} : Finset _) ⊆ D.active := singleton_subset_iff.mpr a.active
  have hu : ({a.first} : Finset _) ⊆ D.marks {i} := by simp [marks,a.all]
  have h : ∀ j ∈ ({i} : Finset _), Fixed x D.z (D.rails j) := by
    intro j hj
    rw [mem_singleton.mp hj]
    exact fun _ e => hx _ (mem_union_left _ e)
  have h₀ (v) (hne : v ≠ a.first) (hl : v ∈ D.live) (hch : sig C v x ≠ sig C v y) :
      ∃ z ≤ v, sig C z x ≠ sig C z y ∧ z ∈ ({q,a.top,a.second} : Finset _) := by
    obtain ⟨z,hz,hn,he,hz'⟩ := first_outside hs hu px py hv h hl (notMem_singleton.mpr hne) hch
    refine ⟨z,hz,he,?_⟩
    rcases hz' with hm|⟨r,hr,h⟩
    · simp [marks,a.all,notMem_singleton.mp hn] at hm
      simp [hm]
    rw [mem_singleton.mp hr] at h
    have hm := a.followed h
    simp only [mem_insert,mem_singleton] at hm ⊢
    tauto
  have hb : sig C a.block y = a.bit := by
    by_contra hne
    obtain ⟨v,hv,_,hm⟩ := h₀ _ a.ne (D.prior _ _ (feeds a.core.left)).1
      (fun e => hne (e.symm.trans hh))
    have ht := hv.trans_lt (exit_lt a.core.left)
    simp [ht.ne,(ht.trans_le a.crown.before).ne,(ht.trans a.late).ne] at hm
  have hy : Fixed y D.z a.pins := fun _ e =>
    (hv _ (fun h => disjoint_left.mp a.free e (hs h))).symm.trans (hx _ e)
  obtain ⟨h₁,h₂,h₃⟩ := a.blocked_signal px hx hh
  obtain ⟨h₄,h₅,h₆⟩ := a.blocked_signal py hy hb
  obtain ⟨w,_,hne,hw⟩ := h₀ _ a.out.symm D.keep he
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|e|e
  · exact hne (h₁.trans h₄.symm)
  · rw [e,h₂,h₅] at hne
    contradiction
  rw [e,h₃,h₆] at hne
  contradiction

end Return

end QGCT.Quantum.Residual.Frame
