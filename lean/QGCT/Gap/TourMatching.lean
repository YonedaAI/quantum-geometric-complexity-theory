module

public import QGCT.Gap.TourIncidence

/-!
# From an oriented matching to an integral price

Orient each matched edge away from its matched vertex.
For general hyperedges this requires an explicit consistency
hypothesis. On every two-uniform family consistency follows
from distinctness of the matched edges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin n}

variable {F : Finset (Finset (Fin n))} {A B I J : Finset (Fin n)}

open Arc.Products

def Wide (F : Finset (Finset (Fin n))) := ∀ A ∈ F, 2 ≤ A.card

def Pairs (F : Finset (Finset (Fin n))) := ∀ A ∈ F, A.card = 2

theorem Pairs.wide (p : Pairs F) : Wide F := fun _ ha => (p _ ha).ge

theorem Wide.guarded (h : Wide F) : Guarded (goals F) := by
  apply Tournament.guarded
  · rintro _ ⟨A,ha,rfl⟩
    have hn := h A ha
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    simp [term,positive]
    exact ⟨i,hi⟩
  · rintro _ ⟨A,_,rfl⟩
    simp [term,positive]
  rintro _ ⟨A,ha,rfl⟩ i he
  have he' : A = {i} := distinct n (he.trans (by funext x; simp [term,positive]))
  have hu := h A ha
  rw [he',card_singleton] at hu
  omega

def orient (R : Fin n → Fin n → Prop) (i j : Fin n) :=
  R i j ∨ ¬ R j i ∧ i < j

def extend (R : Fin n → Fin n → Prop)
    (h : ∀ i j, i ≠ j → R i j → ¬R j i) : Tests n where
  row i j := decide (orient R i j)
  skew i j he := by
    have ha := h i j he
    unfold orient
    by_cases hu : R i j
    · simp [hu,ha hu]
    by_cases hv : R j i
    · simp [hu,hv]
    rcases lt_or_gt_of_ne he with hl|hl <;> simp [hu,hv,hl,hl.not_gt]

theorem visible (T : Tests n) (h : i ∈ A) (hu : ∀ j ∈ A, i ≠ j → T.row i j = true) :
    T.Change i (term A) := by
  have hl : positive A (T.low i) = false := by
    simp [positive]
    exact ⟨i,h,by simp [Tests.low]⟩
  have hh : positive A (T.high i) = true := by
    simp only [positive,decide_eq_true_eq]
    intro j hj
    by_cases he : j = i
    · simp [Tests.high,he]
    simpa [Tests.high,he] using hu j hj (Ne.symm he)
  simp [Tests.Change,term,hl,hh]

namespace Matching

variable (M : Matching F)

def seeks (i j : Fin n) := i ∈ M.chosen ∧ j ∈ M.edge i

def Consistent := ∀ i j, i ≠ j → M.seeks i j → ¬M.seeks j i

theorem pair_eq (p : Pairs F) (h : i ≠ j) (hs : M.seeks i j) : M.edge i = {i,j} := by
  symm
  apply eq_of_subset_of_card_le
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact M.inside _ hs.1
    exact hs.2
  rw [card_pair h,p _ (M.valid i hs.1)]

theorem consistent (p : Pairs F) : M.Consistent := by
  intro i j h hs ht
  exact h (M.distinct i hs.1 j ht.1 (by rw [M.pair_eq p h hs,M.pair_eq p h.symm ht,
    Finset.pair_comm]))

theorem certificate (hw : Wide F) (hc : M.Consistent) :
    ∃ p : SubmodPrice n 1, F.card + M.chosen.card ≤ p.value (goals F) := by
  let T := extend M.seeks hc
  refine ⟨T.price hw.guarded,?_⟩
  rw [Tests.full,goals_card]
  apply Nat.add_le_add_left
  apply card_le_card
  intro i hi
  have hf : term (M.edge i) ∈ goals F := ⟨M.edge i,M.valid i hi,rfl⟩
  apply mem_tags.mpr
  refine ⟨_,hf,hw.guarded.noninput _ hf,visible T (M.inside i hi) ?_⟩
  intro j hj _
  exact decide_eq_true (.inl ⟨hi,hj⟩ : orient M.seeks i j)

end Matching

theorem Pairs.certificate (p : Pairs F) :
    ∃ q : SubmodPrice n 1, F.card + minimum F ≤ q.value (goals F) := by
  obtain ⟨M,hM⟩ := matching F
  rw [← hM]
  exact M.certificate p.wide (M.consistent p)

end QGCT.Gap.Library.Tournament
