module

public import QGCT.Gap.ColorMerge

/-!
# Every multicoloring gives a batch saving

Prepare all color pools at cost two each, then extract d full
layers for free and finish each residual pool with one gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V : Type} {G : V → V → Prop} {n N d : ℕ} {S : Pool n}

namespace Assembly

variable (P : Assembly G S)

theorem begin_batch {A : Multiset (Set V)} (h : Valid G A) :
    ∃ c ≤ 2*A.card, Run (invariantRules n 2) (A.card • {∅}) (A.map P.state) c := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp only [Multiset.card_zero,zero_smul,Multiset.map_zero]; exact .refl _⟩
  | cons I A ih =>
    rw [← Multiset.singleton_add,valid_add,valid_single] at h
    obtain ⟨c,hc,hr⟩ := ih h.2
    refine ⟨profileCost 2 (P.state I)+c,?_,?_⟩
    · exact (Nat.add_le_add (P.start I h.1) hc).trans (by rw [Multiset.card_cons]; omega)
    rw [← Multiset.singleton_add,Multiset.map_add,Multiset.map_singleton,Multiset.card_add,
      Multiset.card_singleton,add_smul,one_smul]
    exact (starting_run _ _).add hr

theorem finish_base (A : Multiset (Set V)) :
    Run (invariantRules n 2) (A.map P.state) (A.card • {S}) A.card := by
  induction A using Multiset.induction_on with
  | empty => simp only [Multiset.card_zero,zero_smul,Multiset.map_zero]; exact .refl _
  | cons I A ih =>
    have hh := (visible_run 2 (discard_run (P.mono (Set.empty_subset I)))).trans P.last
    rw [← Multiset.singleton_add,Multiset.map_add,Multiset.map_singleton,Multiset.card_add,
      Multiset.card_singleton,add_smul,one_smul]
    exact hh.add ih

theorem finish {A : Multiset (Set V)} (hd : d ≤ A.card) (hc : ∀ v, d ≤ mass (present v) A) :
    Run (invariantRules n 2) (A.map P.state) (A.card • {S}) (A.card-d) := by
  induction d generalizing A with
  | zero => exact P.finish_base A
  | succ d ih =>
    obtain ⟨B,hb,hm,hr⟩ := P.strip (by omega) hc
    have hh := hr.trans ((ih (by omega) hm).left {S})
    rw [show 0+(B.card-d) = A.card-(d+1) by omega] at hh
    rw [show A.card = 1+B.card by omega,add_smul,one_smul]
    rw [hb.symm,add_comm B.card 1] at hh
    exact hh

include P in
theorem upper [Nonempty V] (h : Coloring G N d) : invariantCost 2 S N + d ≤ 3*N := by
  have hd := h.size
  obtain ⟨A,rfl,ha,hc⟩ := h
  obtain ⟨c,he,hr⟩ := P.begin_batch ha
  have hu : invariantCost 2 S A.card ≤ c+(A.card-d) := cost_le (hr.trans (P.finish hd hc))
  omega

end Assembly

theorem equivalence [Nonempty V] (D : Diagram G n) (P : Assembly G S) (hs : D.Full S) :
    invariantCost 2 S N + d ≤ 3*N ↔ Coloring G N d :=
  ⟨D.necessary hs,P.upper⟩

end QGCT.Gap.Slices.Colors
