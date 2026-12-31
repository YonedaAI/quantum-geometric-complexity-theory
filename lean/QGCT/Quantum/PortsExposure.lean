module

public import QGCT.Quantum.PortsMarkers

/-!
# Capping the number of dead wires

Only gains with at most one dead gate per single label and none
per pair are needed. Every other paid gate has an inside operand.
Every nonbinary gate has at most one slot, even if it is unpaid.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Ports

open QGCT.BooleanSemantics QGCT.Quantum.Frontier

variable {m : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j : Fin (m*m)} {w : Wire (m*m) C.size}

abbrev discarded (A : Finset (Gain C (arcInputs m))) := A.biUnion Gain.dead

lemma discard_limit (h : Pack A) (hs : ∀ p ∈ A, Capped p) :
    (discarded A).card+(used A).card ≤ 2*A.card := by
  unfold used
  rw [card_biUnion h.labels]
  refine le_trans (Nat.add_le_add_right card_biUnion_le _) ?_
  rw [← sum_add_distrib]
  exact (sum_le_sum hs).trans_eq (by simp [mul_comm])

private lemma at_gate (A : Finset (Gain C (arcInputs m))) (g : Fin C.size) :
    (args C g \ inside A).card + (if g ∈ Bridge.unary C then 1 else 0) +
      (if g ∈ spent A \ discarded A then 1 else 0) ≤ 2 := by
  have ha : (args C g).card + (if g ∈ Bridge.unary C then 1 else 0) ≤ 2 := by
    split
    · rename_i h
      have hb : (args C g).card ≤ signature.Arity (C.program.lines g).op :=
        card_image_le.trans (by simp)
      have := (mem_filter.mp h).2
      omega
    exact card_args C g
  by_cases hs : g ∈ spent A \ discarded A
  · rw [ite_eq_left hs]
    obtain ⟨hg,hd⟩ := mem_sdiff.mp hs
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hg
    obtain ⟨w,hw,b,hb⟩ := p.saved g he
      (fun h => hd (mem_biUnion.mpr ⟨p,hp,h⟩))
    have hh : (args C g \ inside A).card < (args C g).card := card_lt_card
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hw)).2 (fixed_inside hp hb)⟩
    omega
  rw [ite_eq_right hs]
  have hl := card_le_card (show args C g \ inside A ⊆ _ from sdiff_subset)
  omega

theorem exposure (h : Pack A) (hs : ∀ p ∈ A, Capped p) :
    (externalWires A).card+(Bridge.unary C).card+(used A).card ≤
      (spent A).card+2*(extra A).card+2*A.card+(leftovers A).card := by
  have he : (externalWires A).card ≤ ∑ g ∈ covered A, (args C g \ inside A).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro w hw
    obtain ⟨hs,hi⟩ := mem_sdiff.mp hw
    obtain ⟨g,hg,ha⟩ := mem_biUnion.mp hs
    exact mem_biUnion.mpr ⟨g,hg,mem_sdiff.mpr ⟨ha,hi⟩⟩
  have hs' : spent A \ discarded A ⊆ covered A := sdiff_subset.trans (spent_sub _)
  have hd := sum_le_sum (s:=covered A) fun g _ => at_gate A g
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,
    show (covered A).filter (· ∈ spent A \ discarded A) = spent A \ discarded A by
      ext g
      exact mem_filter.trans (and_iff_right_of_imp fun h => hs' h)] at hd
  have hu : (leftovers A).card+((covered A).filter (· ∈ Bridge.unary C)).card =
      (Bridge.unary C).card := by
    rw [show (covered A).filter (· ∈ Bridge.unary C) = Bridge.unary C ∩ covered A by
      ext; simp [and_comm]]
    exact card_sdiff_add_card_inter _ _
  simp only [Nat.cast_id,sum_const,nsmul_eq_mul] at hd
  have ht : (spent A).card ≤ (spent A \ discarded A).card+(discarded A).card :=
    card_le_card_sdiff_add_card
  have := covered_count A
  have := discard_limit h hs
  omega

end QGCT.Quantum.Ports
