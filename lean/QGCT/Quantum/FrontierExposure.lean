module

public import QGCT.Quantum.FrontierBoundary

/-!
# Two bounds for the number of entering wires

If a paid gate has an internal operand, it loses a slot for outside
wires. If it has no such operand and has positive arity, pick a covered
consumer. The distinct output wires then occupy inside slots. The two
counts can be combined without assuming that the chosen slots differ.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus QGCT.Quantum.Localize

namespace QGCT.Quantum.Frontier

variable {n m d : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}

def externalWires (A : Finset (Gain C E)) :=
  (covered A).biUnion (args C) \ inside A

private lemma deficit (hg : g ∈ spent A \ isolated A) :
    (args C g \ inside A).card + 1 ≤ 2 := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hg
  by_cases h : Disjoint (args C g) (inside A)
  · have he : ¬0 < signature.Arity (C.program.lines g).op :=
      fun hp => hn (mem_filter.mpr ⟨hs,h,hp⟩)
    have hb : (args C g).card ≤ signature.Arity (C.program.lines g).op :=
      card_image_le.trans (by simp)
    have hh := card_le_card (show args C g \ inside A ⊆ _ from sdiff_subset)
    omega
  obtain ⟨w,ha,hb⟩ := not_disjoint_iff.mp h
  have he : (args C g \ inside A).card < (args C g).card := card_lt_card
    ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs ha)).2 hb⟩
  have := card_args C g
  omega

private lemma entering (A : Finset (Gain C E)) :
    (externalWires A).card + (spent A).card ≤ 2*(covered A).card + (isolated A).card := by
  let B := spent A \ isolated A
  have hB : B ⊆ covered A := sdiff_subset.trans (spent_sub _)
  have he : (externalWires A).card ≤ ∑ g ∈ covered A, (args C g \ inside A).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro w hw
    obtain ⟨hs,hi⟩ := mem_sdiff.mp hw
    obtain ⟨g,hg,ha⟩ := mem_biUnion.mp hs
    exact mem_biUnion.mpr ⟨g,hg,mem_sdiff.mpr ⟨ha,hi⟩⟩
  have hd : (∑ g ∈ covered A, ((args C g \ inside A).card + if g ∈ B then 1 else 0)) ≤
      ∑ _ ∈ covered A, 2 := by
    apply sum_le_sum
    intro g _
    split
    · exact deficit (by assumption)
    exact (card_le_card sdiff_subset).trans (card_args _ _)
  rw [sum_add_distrib,sum_boole,show (covered A).filter (· ∈ B) = B by
    ext g
    exact mem_filter.trans (and_iff_right_of_imp fun h => hB h)] at hd
  simp only [Nat.cast_id,sum_const,nsmul_eq_mul] at hd
  have ht : (spent A).card ≤ B.card+(isolated A).card := card_le_card_sdiff_add_card
  omega

private lemma leaving (hn : Normal C) (A : Finset (Gain C E)) :
    (externalWires A).card + (isolated A).card ≤ 2*(covered A).card := by
  let T := (isolated A).image (Wire.gate (inputCount:=n))
  have ht : T.card = (isolated A).card :=
    card_image_of_injective _ (fun _ _ h => Wire.gate.inj h)
  have hsub : T ⊆ inside A := image_subset_iff.mpr fun _ h =>
    gate_inside.mpr (spent_sub _ (mem_filter.mp h).1)
  have hs : externalWires A ∪ T ⊆ (covered A).biUnion (args C) := by
    refine union_subset sdiff_subset (image_subset_iff.mpr ?_)
    exact fun _ h => mem_biUnion.mpr (isolated_after hn h)
  have hd : Disjoint (externalWires A) T := sdiff_disjoint.mono_right hsub
  rw [← ht,← card_union_of_disjoint hd]
  exact (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum
    fun g _ => card_args C g).trans_eq (by simp [mul_comm])))

theorem exposure (hn : Normal C) (A : Finset (Gain C E)) :
    2*(externalWires A).card ≤ 3*(spent A).card+4*(extra A).card := by
  have := covered_count A
  have := entering A
  have := leaving hn A
  omega

end QGCT.Quantum.Frontier
