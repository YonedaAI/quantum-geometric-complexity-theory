module

public import QGCT.Quantum.PinCutDry

/-!
# Charging only genuine receivers

A gate taking only raw inputs contributes zero receiving slots, whether it belongs to the retained subgraph or to the bounded regions. Only external gate outputs in the retained subgraph need the boundary allowance.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

def billable (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (narrow A).filter fun w => ∃ g ∈ outer A k t, w = .gate g

lemma wet {S : Finset (Fin C.size)} (h : ∃ r ∈ S, Feeds C g r) :
    ∃ r ∈ S \ dry A, Feeds C g r := by
  obtain ⟨r,hr,er⟩ := h
  exact ⟨r,mem_sdiff.mpr ⟨hr,fun h' => (mem_filter.mp h').2 _ er⟩,er⟩

lemma wet_supplies {X Y : Finset (Fin C.size)} (hs : Disjoint X Y) :
    (supply C X Y).card+(supply C Y Y).card ≤ (Y \ dry A).card+(Y.filter (Pure C)).card := by
  let U := supply C X Y
  let V := supply C Y Y
  have hd : Disjoint U V := hs.mono sub_supply sub_supply
  have ho : ∀ g ∈ U ∪ V, ∃ h ∈ Y \ dry A, Feeds C g h := by
    intro g hg
    rcases mem_union.mp hg with hu|hv
    · exact wet (mem_supply.mp hu).2
    exact wet (mem_supply.mp hv).2
  rw [← card_union_of_disjoint hd]
  refine (occupy _ _ ho).trans ((sum_le_sum (fun h _ => pure_slots C (U ∪ V) h)).trans ?_)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_boole]
  exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ sdiff_subset)) _

theorem wet_outer (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :
    (supply C (reserved A) (outer A k t)).card ≤ (outer A k t \ dry A).card+
      (billable A k t).card+(extra A).card+(leftovers A).card+
        (large C k).card+(transition A k t).card+1 := by
  let S := outer A k t
  let T := S.filter (Pure C)
  let V := T \ supply C S S
  let B := billable A k t
  have hd : Disjoint (reserved A) S := disjoint_left.mpr fun _ hr h =>
    outside (mem_sdiff.mp h).1 hr
  have hw : (V \ exceptions A k t).card ≤ (insert (C.outputs 0) B).card := by
    apply card_le_card_of_injOn Wire.gate _ (fun _ _ _ _ e => Wire.gate.inj e)
    intro g hg
    obtain ⟨hv,he⟩ := mem_sdiff.mp hg
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hv
    obtain ⟨ho,hp⟩ := mem_filter.mp ht
    exact mem_insert.mpr ((mem_insert.mp (end_wire ho hp hn he)).imp_right
      fun h' => mem_filter.mpr ⟨h',g,ho,rfl⟩)
  have hx : (supply C (reserved A) S).card+(supply C S S).card ≤ (S \ dry A).card+T.card :=
    wet_supplies hd
  have := card_insert_le (C.outputs 0) B
  have := exceptional_count A k t
  have : V.card ≤ (V \ exceptions A k t).card+(exceptions A k t).card :=
    card_le_card_sdiff_add_card
  have : T.card ≤ V.card+(supply C S S).card := card_le_card_sdiff_add_card
  change (supply C (reserved A) S).card ≤ (S \ dry A).card+B.card+_+_+_+_+1
  omega

include f

lemma wet_direct (k t : ℕ) :
    (remainder A k t (directSet A)).card ≤ (layer A k t \ dry A).card+(doubles A k t).card := by
  let D := remainder A k t (directSet A)
  let I := layer A k t \ dry A
  have hs : directSet A ⊆ reserved A := subset_union_left
  have ho : ∀ g ∈ D, ∃ h ∈ I, Feeds C g h :=
    fun g hg => wet (inner_forward f hs g hg)
  refine (occupy D _ ho).trans ?_
  calc
    _ ≤ ∑ h ∈ I, (1+if 1 < (slots C (directSet A) h).card then 1 else 0) := by
      refine sum_le_sum fun h _ => ?_
      have he : slots C D h ⊆ slots C (directSet A) h := filter_subset_filter _ sdiff_subset
      have := card_le_card he
      have := slot_bound (C:=C) (directSet A) h
      split <;> omega
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_boole]
      exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ sdiff_subset)) _

lemma wet_joint (k t : ℕ) :
    (remainder A k t (reserved A)).card+(doubles A k t).card ≤
      2*(layer A k t \ dry A).card := by
  let D := remainder A k t (reserved A)
  have hd : Disjoint D (doubles A k t) := by
    exact disjoint_left.mpr fun h hh he =>
      outside (layer_sub (mem_filter.mp he).1) (mem_sdiff.mp hh).1
  have h (g) (hg : g ∈ D ∪ doubles A k t) : ∃ h ∈ layer A k t \ dry A, Feeds C g h := by
    apply wet
    rcases mem_union.mp hg with hg|hg
    · exact inner_forward f (Subset.refl _) _ hg
    obtain ⟨r,hr,er⟩ := Reclaim.forward_both f (double_merge hg)
    exact ⟨r,stays (mem_filter.mp hg).1 er (mem_compl.mp hr),er⟩
  rw [← card_union_of_disjoint hd]
  exact (occupy _ _ h).trans ((sum_le_sum fun _ _ => slot_bound _ _).trans_eq
    (by simp [mul_comm]))

omit f in
lemma wet_total (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :
    (outer A k t \ dry A).card+(layer A k t \ dry A).card+(dry A).card =
      (available A).card := by
  have hd : Disjoint (outer A k t \ dry A) (layer A k t \ dry A) :=
    disjoint_left.mpr fun _ h e => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_sdiff.mp e).1
  rw [← card_union_of_disjoint hd,← union_sdiff_distrib,outer,sdiff_union_of_subset layer_sub]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

end QGCT.Quantum.PinCut
