module

public import QGCT.Quantum.GuardVolume

/-!
# Stopping each unbranched walk within a fixed distance

A second covering argument selects extra roots among the first
k² steps of each unbranched walk. Its cost is at most twice the
original number of gates divided by k.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart.Masks.Anchor

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Chart C A} {R : D.Masks k} (Z : R.Anchor)

variable {g h t : Fin C.size}

def advance (g : Fin C.size) :=
  if h : g ∈ Z.retained ∧ g ∉ Z.stops then
    (card_eq_one.mp (Z.next_unique h.1 h.2)).choose else g

lemma next_eq (hg : g ∈ Z.retained) (hn : g ∉ Z.stops) :
    Z.nexts g = {Z.advance g} := by
  rw [advance,dite_eq_left ⟨hg,hn⟩]
  exact (card_eq_one.mp (Z.next_unique hg hn)).choose_spec

lemma step_advance (hg : g ∈ Z.retained) (hn : g ∉ Z.stops) :
    R.step g (Z.advance g) ∧ Z.advance g ∈ Z.retained :=
  Z.mem_nexts.mp (by rw [Z.next_eq hg hn];exact mem_singleton_self _)

def walk (g : Fin C.size) : ℕ → Fin C.size
  | 0 => g
  | d+1 => Z.advance (walk g d)

lemma walk_kept (hg : g ∈ Z.retained) (d : ℕ) : Z.walk g d ∈ Z.retained := by
  induction d with
  | zero => exact hg
  | succ d hd =>
    rw [walk]
    by_cases hs : Z.walk g d ∈ Z.stops
    · simp [advance,hs,hd]
    exact (Z.step_advance hd hs).2

lemma walk_strict (hg : g ∈ Z.retained) {d : ℕ}
    (hu : ∀ i < d, Z.walk g i ∉ Z.stops)
    (i j : ℕ) (hi : i < j) (hj : j ≤ d) : Z.walk g i < Z.walk g j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := (R.step_info (Z.step_advance (Z.walk_kept hg j) (hu _ hj)).1).2.1
    rw [walk]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
    · exact h
    exact (ih hlt (by omega)).trans h

def history (g : Fin C.size) := (range (k*k)).image (Z.walk g)

lemma history_card (hg : g ∈ Z.retained)
    (h : ∀ i < k*k, Z.walk g i ∉ Z.stops) : (Z.history g).card = k*k := by
  have hinj : Set.InjOn (Z.walk g) ↑(range (k*k)) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hlt | hlt | hlt
    · exact ((Z.walk_strict hg h i j hlt (mem_range.mp hj).le).ne he).elim
    · exact hlt
    exact ((Z.walk_strict hg h j i hlt (mem_range.mp hi).le).ne he.symm).elim
  rw [history,card_image_of_injOn hinj,card_range]

structure Cut where
  extra : Finset (Fin C.size)
  kept : extra ⊆ Z.retained
  cost : k*extra.card ≤ 2*C.size
  hits : ∀ g ∈ Z.retained, ∃ i < k*k, Z.walk g i ∈ Z.stops ∪ extra

theorem cut (hk : 0 < k) : Nonempty Z.Cut := by
  obtain ⟨T,L,hc,hs⟩ := Scope.sparse_cover Z.history hk
  let U := (T ∪ L) ∩ Z.retained
  refine ⟨⟨U,inter_subset_right,?_,?_⟩⟩
  · rw [Fintype.card_fin,← two_mul] at hc
    exact (Nat.mul_le_mul_left k ((card_le_card inter_subset_left).trans
      (card_union_le _ _))).trans hc
  intro g hg
  by_contra! h
  have hL : g ∉ L := fun h' => h 0 (Nat.mul_pos hk hk)
    (mem_union_right _ (mem_inter.mpr ⟨mem_union_right _ h',hg⟩))
  have ht : Disjoint (Z.history g) T := by
    apply disjoint_left.mpr
    intro t ht hT
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact h j (mem_range.mp hj)
      (mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ hT,Z.walk_kept hg j⟩))
  have hw (i) (hi : i < k*k) : Z.walk g i ∉ Z.stops := fun hh => h i hi (mem_union_left _ hh)
  exact (hs g hL ht).ne (Z.history_card hg hw)

end QGCT.Quantum.Guard.Chart.Masks.Anchor
