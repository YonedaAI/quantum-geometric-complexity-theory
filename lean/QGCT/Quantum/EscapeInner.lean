module

public import QGCT.Quantum.EscapeOuter

/-!
# The two slot counts inside the bounded regions

Each reserved gate not reaching the outer set uses an inner slot. Every gate that merges two direct outputs must itself send its result to an inner slot.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)


variable {D : Finset (Fin C.size)}

def doubles (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (layer A k t).filter fun h => 1 < (slots C (directSet A) h).card

lemma double_merge (hh : h ∈ doubles A k t) : h ∈ Reclaim.merges A := by
  obtain ⟨e,n⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨mem_compl.mpr fun q => outside (layer_sub e) (mem_union_left _ q),n⟩

lemma stays (hh : h ∈ layer A k t) (e : Feeds C h g) (hr : g ∉ reserved A) :
    g ∈ layer A k t := by
  cases t with
  | zero => simp [layer] at hh
  | succ t =>
    have hs := (layer_step.mp hh).2.2.2.2
    exact layer_mono ((mem_union.mp (hs (mem_users.mpr e))).resolve_left hr)

def remainder (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (D : Finset (Fin C.size)) :=
  D \ supply C D (outer A k t)

lemma remainder_sum (A : Finset (Gain C (arcInputs m))) (k t : ℕ)
    (D : Finset (Fin C.size)) :
    (remainder A k t D).card+(supply C D (outer A k t)).card = D.card :=
  card_sdiff_add_card_eq_card sub_supply

variable (f : Rigid A)
include f

lemma inner_forward (hd : D ⊆ reserved A) (g) (hg : g ∈ remainder A k t D) :
    ∃ h ∈ layer A k t, Feeds C g h := by
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hg
  obtain ⟨h,hu,e⟩ := Pivotal.use_available f g (hd hg)
  by_cases he : h ∈ layer A k t
  · exact ⟨h,he,e⟩
  exact (hn (mem_supply.mpr ⟨hg,h,mem_sdiff.mpr ⟨hu,he⟩,e⟩)).elim

lemma inner_direct (k t : ℕ) :
    (remainder A k t (directSet A)).card ≤ (layer A k t).card+(doubles A k t).card := by
  let D := remainder A k t (directSet A)
  have hs : directSet A ⊆ reserved A := subset_union_left
  refine (occupy D _ (inner_forward (k:=k) (t:=t) f hs)).trans ?_
  calc
    _ ≤ ∑ h ∈ layer A k t, (1+if 1 < (slots C (directSet A) h).card then 1 else 0) := by
      refine sum_le_sum fun h _ => ?_
      have he : slots C D h ⊆ slots C (directSet A) h := filter_subset_filter _ sdiff_subset
      have := card_le_card he
      have := slot_bound (C:=C) (directSet A) h
      split <;> omega
    _ = _ := by simp [sum_add_distrib,doubles]

lemma inner_joint (k t : ℕ) :
    (remainder A k t (reserved A)).card+(doubles A k t).card ≤ 2*(layer A k t).card := by
  let D := remainder A k t (reserved A)
  have hd : Disjoint D (doubles A k t) := by
    exact disjoint_left.mpr fun h hh he =>
      outside (layer_sub (mem_filter.mp he).1) (mem_sdiff.mp hh).1
  have h (g) (hg : g ∈ D ∪ doubles A k t) : ∃ h ∈ layer A k t, Feeds C g h := by
    rcases mem_union.mp hg with hg|hg
    · exact inner_forward f (Subset.refl _) _ hg
    obtain ⟨r,hr,er⟩ := Reclaim.forward_both f (double_merge hg)
    exact ⟨r,stays (mem_filter.mp hg).1 er (mem_compl.mp hr),er⟩
  rw [← card_union_of_disjoint hd]
  exact (occupy _ _ h).trans ((sum_le_sum fun _ _ => slot_bound _ _).trans_eq
    (by simp [mul_comm]))

end QGCT.Quantum.Escape
