module

public import QGCT.Quantum.FrontierVariables

/-!
# Ordinary readers cannot occupy paid slots

Reader and merge outputs have to occupy slots outside the exceptional
set as well as outside the reader set. Both capacity inequalities
can therefore exclude all obstacles from the available gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus QGCT.Quantum.Localize

namespace QGCT.Quantum.Frontier

variable {n m d : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}

def room (A : Finset (Gain C E)) := (direct A)ᶜ \ obstacle A

lemma clear (h : OpenGate A g) : g ∉ obstacle A := by
  simp only [obstacle,mem_union,mem_filter,mem_univ,true_and,not_or]
  exact ⟨⟨not_lt_of_ge h.binary,h.out⟩,h.outside⟩

lemma after_reader (hg : g ∈ direct A) (e : Feeds C g h) : h ∉ obstacle A := by
  obtain ⟨_,a,eg⟩ := mem_direct.mp hg
  exact clear (a.open2 eg e)

lemma after_merge (hg : g ∈ merges A) (e : Feeds C g h) : h ∉ obstacle A := by
  obtain ⟨r,hr⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (mem_filter.mp hg).2)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
  obtain ⟨_,a,er⟩ := mem_direct.mp h₁
  exact clear (a.open3 er h₂ e)

lemma count_room (A : Finset (Gain C E)) :
    (direct A).card + (room A).card + (obstacle A).card = C.size := by
  have hs : obstacle A ⊆ (direct A)ᶜ := by
    intro g hg
    apply mem_compl.mpr
    intro hn
    obtain ⟨_,a,e⟩ := mem_direct.mp hn
    exact clear (a.open1 e) hg
  have hh := card_add_card_compl (direct A)
  rw [Fintype.card_fin] at hh
  rw [add_assoc,room,card_sdiff_add_card_eq_card hs,hh]

lemma occupancy_left (f : Frame A) :
    (direct A).card ≤ (room A).card + (merges A).card := by
  have hu (g) (hg : g ∈ direct A) : ∃ k ∈ room A, Feeds C g k := by
    obtain ⟨k,hk,e⟩ := f.forward g hg
    exact ⟨k,mem_sdiff.mpr ⟨hk,after_reader hg e⟩,e⟩
  refine (occupy _ _ hu).trans ?_
  calc
    _ ≤ ∑ k ∈ room A, (1 + if 1 < (slots C (direct A) k).card then 1 else 0) :=
      sum_le_sum fun k _ => by
        have := slot_bound (C:=C) (direct A) k
        split <;> omega
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id]
      exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ sdiff_subset)) _

lemma occupancy_right (f : Rigid A) :
    (direct A).card + (merges A).card ≤ 2*(room A).card := by
  have hd : Disjoint (direct A) (merges A) :=
    disjoint_left.mpr fun _ hg hm => mem_compl.mp (mem_filter.mp hm).1 hg
  rw [← card_union_of_disjoint hd]
  have hu (g) (hg : g ∈ direct A ∪ merges A) : ∃ k ∈ room A, Feeds C g k := by
    rcases mem_union.mp hg with h | h
    · obtain ⟨k,hk,e⟩ := f.forward g h
      exact ⟨k,mem_sdiff.mpr ⟨hk,after_reader h e⟩,e⟩
    obtain ⟨k,hk,e⟩ := f.forward_merge g h
    exact ⟨k,mem_sdiff.mpr ⟨hk,after_merge h e⟩,e⟩
  exact (occupy _ _ hu).trans ((sum_le_sum fun k _ => slot_bound _ k).trans_eq
    (by simp [mul_comm]))

theorem slot_price (f : Rigid A) :
    10*(labels A).card + 3*(obstacle A).card ≤ 3*C.size := by
  have := count_room A
  have := occupancy_right f
  have := occupancy_left f.toFrame
  have := f.reader_count
  omega

end QGCT.Quantum.Frontier
