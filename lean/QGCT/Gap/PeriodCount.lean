module

public import QGCT.Gap.PeriodPeel
public import QGCT.Gap.PeriodIncidence

/-!
# Bounding the number of possible support reductions

A coordinate outside every requested hyperedge contributes
one fixed positive dual slack. The primal point can take zero
there. Only the number of incidences matters in the bound.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Incidence

variable (E : ι → Finset κ)
variable {x : κ → ℝ} {y : ι → ℝ} {w : ι ⊕ κ → ℝ} {N m : ℕ}

def squareBound := ∏ i, (E i).card

def width := 2*(Fintype.card ι + ∑ i, (E i).card)

def inactive := univ.filter fun j => ∀ i, j ∉ E i

@[simp] theorem mem_inactive (j : κ) : j ∈ inactive E ↔ ∀ i, j ∉ E i := by simp [inactive]

theorem inactive_count :
    Fintype.card κ ≤ (inactive E).card + ∑ i, (E i).card := by
  have h : univ ⊆ (inactive E) ∪ (univ.biUnion E) := by
    intro j _
    by_cases he : ∃ i, j ∈ E i
    · obtain ⟨i,hi⟩ := he
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
    exact mem_union_left _ ((mem_inactive E j).mpr (not_exists.mp he))
  rw [← card_univ]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

omit [Fintype ι] in
theorem standard (h : ∀ i, (E i).Nonempty) : Standard (row E) where
  axis j := ⟨.inr j,fun z => apply_right E z j⟩
  nonneg i j := by
    rcases i with i|t
    · simp [row]; split <;> simp
    simp [row,Pi.single_apply]; split <;> simp
  positive i := by
    rcases i with i|j
    · obtain ⟨j,hj⟩ := h i
      exact ⟨j,by simp [row,hj]⟩
    exact ⟨j,by simp [row]⟩

theorem model (h : ∀ i, (E i).Nonempty) :
    Model (row E) rhs (squareBound E) where
  toStandard := standard E h
  entries := integer_row E
  data i := by
    rcases i with i|j
    · exact ⟨1,by simp [rhs]⟩
    exact ⟨0,by simp [rhs]⟩
  feasible_pos := nonneg E
  det_bound := bound E h

theorem minimum_support (x : κ → ℝ) (w : ι ⊕ κ → ℝ)
    (h : Contest (row E) rhs x w) :
    (inactive E).card ≤ (live (profile (row E) rhs x w)).card := by
  refine card_le_card_of_injOn (fun j => Sum.inr (Sum.inr j)) ?_ ?_
  · intro j hj
    have he := congrFun h.total j
    rw [mix_eq] at he
    have hs : load E (w ∘ Sum.inl) j = 0 := by
      simp [load,(mem_inactive E j).mp hj]
    rw [hs,zero_add,Pi.one_apply] at he
    exact (mem_live _).mpr (show w (.inr j) ≠ 0 by rw [he]; exact one_ne_zero)
  intro i _ j _ he
  exact Sum.inr.inj (Sum.inr.inj he)

theorem upper_support (x : κ → ℝ) (w : ι ⊕ κ → ℝ)
    (hz : ∀ j ∈ inactive E, x j = 0) :
    (live (profile (row E) rhs x w)).card ≤ (inactive E).card + width E := by
  let f : κ ↪ (ι ⊕ κ) ⊕ (ι ⊕ κ) :=
    ⟨fun j => .inl (.inr j),fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩
  have hd : Disjoint (live (profile (row E) rhs x w)) ((inactive E).map f) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨j,hj,rfl⟩ := mem_map.mp he
    apply (mem_live _).mp hi
    change slack (row E) rhs x (.inr j) = 0
    rw [slack,apply_right,hz j hj,rhs,sub_zero]
  have ht := card_le_univ (live (profile (row E) rhs x w) ∪ (inactive E).map f)
  rw [card_union_of_disjoint hd,card_map,Fintype.card_sum,Fintype.card_sum] at ht
  have := inactive_count E
  unfold width
  omega

end Incidence

end QGCT.Gap.Cover.Determinants
