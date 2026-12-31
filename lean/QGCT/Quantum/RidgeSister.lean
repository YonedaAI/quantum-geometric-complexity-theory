module

public import QGCT.Quantum.RidgeMerger

/-!
# A separate terminal arm has exactly two outgoing readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)} {r s t : Fin C.size}

open scoped Classical

variable {d' j' : Bool}

variable {F : Finset (Fin C.size)}

namespace Bases

variable (a : D.Bases k P X Y U V q u s v b b)

include a

lemma sister_ends (hp : D.Pair v j' (.gate u) (.gate q)) :
    D.exits s ⊆ D.frontline k X Y := by
  intro r hr
  by_contra hn
  have eq := (a.later a.hs hr (mem_sdiff.mpr ⟨live_exit hr,hn⟩)).resolve_left (exit_lt hr).ne'
  subst r
  have hh := feeds hr
  simp [hp.deps,a.us.symm,a.qs.symm] at hh

lemma sister_forced (hs : D.Arm k X Y U q s b) :
    ∃ T ⊆ D.doubles k X Y, T.card = 3 ∧
      D.FixedAt (8*P) T b 1 (.gate q) b ∧ D.FixedAt (8*P) T b 1 (.gate s) b ∧
      Disjoint (D.exits s) (D.marks T) := by
  obtain ⟨T,ht,hc,he,h₁,g,hg,hp⟩ := a.left.triple a.toBasin hs a.qs
  have h₂ := hp.constant a.toRules hg h₁
  refine ⟨_,ht,hc,h₁.reduce (by decide),h₂.reduce (by decide),disjoint_left.mpr ?_⟩
  intro r hr h
  obtain ⟨i,hi,hr'⟩ := mem_biUnion.mp h
  obtain ⟨t,_,_,ht',ha⟩ := he _ hi
  have hn : t ≠ r := by
    have hl := exit_lt hr
    rcases ha with h|h
    · exact (((exit_lt h).trans (exit_lt hs.after)).trans hl).ne
    exact ((exit_lt h).trans hl).ne
  exact a.left.prevent a.toBasin hp.swap (.inl (by simp)) (ht hi)
    ⟨ht'.left,hr',hn⟩ ha hr

lemma sister_price (hr : D.Regular k (8*P) X Y)
    (hp : D.Pair v j' (.gate u) (.gate q)) (hs : D.Arm k X Y U q s b)
    (ht : T ⊆ D.doubles k X Y) (hc : T.card = 3)
    (hq : D.FixedAt (8*P) T b 1 (.gate q) b) (hu : D.FixedAt (8*P) T b 1 (.gate s) b)
    (hd : Disjoint (D.exits s) (D.marks T)) :
    (D.exits s).card ≤ 2 ∧ D.payments P Y T b q s v = D.exits s := by
  have h₁ := a.wide.capacity (fun _ h => active_selected (mem_sdiff.mp (ht h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (ht h)).1) hc b
  have h₂ : D.marks T ∪ {q,s,v} ⊆ D.paid (8*P) Y T b :=
    union_subset (hr.marked_paid ht b) (insert_subset
      ((Saved.fixed hq (by decide)).mem (a.clear a.hq))
      (insert_subset ((Saved.fixed hu (by decide)).mem (a.clear a.hs))
        (singleton_subset_iff.mpr (hr.earn (a.clear a.hv) hp.right hq (by decide)))))
  have hm : ({q,s,v} : Finset _) ⊆ D.rest k X Y :=
    insert_subset (a.middle a.hq) (insert_subset (a.middle a.hs)
      (singleton_subset_iff.mpr (a.middle a.hv)))
  have h₃ : Disjoint (D.marks T) {q,s,v} := disjoint_left.mpr fun _ h e =>
    (mem_sdiff.mp (hm e)).2 (marked_front ht h)
  have h₄ := independent.count a.toRegular.independent ht
  rw [hc] at h₄
  have he : (D.payments P Y T b q s v).card ≤ 2 := by
    rw [payments,card_sdiff_of_subset h₂,card_union_of_disjoint h₃,
      show ({q,s,v} : Finset _).card = 3 by simp [a.qs,a.qv,a.sv]]
    omega
  have hh : D.exits s ⊆ D.payments P Y T b q s v := by
    intro g hg
    have hf := a.sister_ends hp hg
    exact mem_sdiff.mpr ⟨hr.earn (safe_front hf).clear hg hu (by decide),
      notMem_union.mpr ⟨disjoint_left.mp hd hg,fun h => (mem_sdiff.mp (hm h)).2 hf⟩⟩
  exact ⟨(card_le_card hh).trans he,(eq_of_subset_of_card_le hh
    (he.trans (a.terminal_size hs.safe.clear (a.sister_ends hp)))).symm⟩

end Bases

end QGCT.Quantum.Residual.Frame
