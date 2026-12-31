module

public import QGCT.Quantum.PromisedRatio

/-!
# Six entering wires suffice for each two-label gain

An argument fixed on a gain cannot be an outside wire. In a tied
two-label gain one gate has both arguments fixed. All other paid
gates have a fixed argument except at most one per single-label gain.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

variable {n : ℕ} {C : Circuit signature n 1} {E X : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h k r s t : Fin C.size} {b : Bool}

open QGCT.Quantum.Frontier QGCT.Quantum.Ports

def leak (A : Finset (Gain C E)) (g : Fin C.size) := (args C g \ inside A).card

lemma two (A : Finset (Gain C E)) (g : Fin C.size) : leak A g ≤ 2 :=
  (card_le_card sdiff_subset).trans (card_args C g)

lemma one {p : Gain C E} (hp : p ∈ A) (hg : g ∈ p.paid) (hd : g ∉ p.dead) :
    leak A g ≤ 1 := by
  obtain ⟨w,hw,c,hc⟩ := p.saved g hg hd
  have hh : leak A g < (args C g).card :=
    card_lt_card ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hw)).2 (fixed_inside hp hc)⟩
  exact Nat.le_of_lt_succ (lt_of_lt_of_le hh (card_args C g))

lemma zero {p : Gain C E} (hp : p ∈ A) (hg : BothFixed C p.i p.j p.b g) :
    leak A g = 0 := by
  rw [leak,card_eq_zero,sdiff_eq_empty_iff_subset]
  intro w hw
  obtain ⟨c,hc⟩ := hg.2 _ hw
  exact fixed_inside hp hc

lemma gain_leak {p : Gain C E} (hp : p ∈ A) (ht : Tied p) :
    ∑ g ∈ p.paid, leak A g ≤ p.labels.card + 4 := by
  have hh := p.paid_count
  have hc := ht.1
  unfold Capped at hc
  by_cases h : p.i = p.j
  · have he : p.labels.card = 1 := by simp [Gain.labels,h]
    calc
      _ ≤ ∑ g ∈ p.paid, (1 + if g ∈ p.dead then 1 else 0) := by
        apply sum_le_sum
        intro g hg
        split
        · exact two _ _
        exact one hp hg (by assumption)
      _ ≤ _ := by
        simp only [sum_add_distrib,sum_const,sum_boole,Nat.cast_id,nsmul_eq_mul,mul_one]
        have := card_le_card (show p.paid.filter (· ∈ p.dead) ⊆ p.dead by
          intro g hg; exact (mem_filter.mp hg).2)
        omega
  have he : p.labels.card = 2 := card_pair h
  obtain ⟨g,hg,hb⟩ := ht.2 h
  rw [← add_sum_erase _ _ hg,zero hp hb,zero_add]
  calc
    _ ≤ ∑ _ ∈ p.paid.erase g, 1 := by
      apply sum_le_sum
      intro t ht
      exact one hp (mem_of_mem_erase ht) (fun hn => by
        have : 0 < p.dead.card := card_pos.mpr ⟨t,hn⟩
        omega)
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,card_erase_of_mem hg];omega

theorem exposure (h : Pack A) (ht : ∀ p ∈ A, Tied p) :
    (externalWires A).card ≤ (used A).card+4*A.card+2*(extra A).card := by
  have he : (externalWires A).card ≤ ∑ g ∈ covered A, leak A g := by
    unfold leak
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro w hw
    obtain ⟨hs,hi⟩ := mem_sdiff.mp hw
    obtain ⟨g,hg,ha⟩ := mem_biUnion.mp hs
    exact mem_biUnion.mpr ⟨g,hg,mem_sdiff.mpr ⟨ha,hi⟩⟩
  have hu : covered A = spent A ∪ extra A := (union_sdiff_of_subset (spent_sub A)).symm
  rw [hu,sum_union (show Disjoint (spent A) (extra A) from sdiff_disjoint.symm),
    spent,sum_biUnion h.gates] at he
  apply he.trans
  apply Nat.add_le_add
  · refine (sum_le_sum fun p hp => gain_leak hp (ht p hp)).trans ?_
    rw [used,card_biUnion h.labels,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  exact (sum_le_sum fun g _ => two A g).trans_eq (by simp [mul_comm])

end QGCT.Quantum.Reclaim
