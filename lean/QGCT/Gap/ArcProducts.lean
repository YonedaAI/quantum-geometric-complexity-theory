module

public import QGCT.Gap.ArcLinked
public import QGCT.Voting.Sources

/-!
# Simultaneous negated conjunctions on a hypergraph

For an antichain of nonempty support sets the output count and
the graph rank of the two-section can be charged simultaneously.
This is sharp when the rank equals the sum of the sizes minus one
per term.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc.Products

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {F : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {i j : Fin n}
  {G : SimpleGraph (Fin n)}

open SimpleGraph

def positive (A : Finset (Fin n)) : BooleanFunction n := fun x => decide (∀ i ∈ A, x i = true)

def term (A : Finset (Fin n)) : BooleanFunction n := fun x => !(positive A x)

def goals (F : Finset (Finset (Fin n))) : Pool n := term '' (F : Set (Finset (Fin n)))

def test (n : ℕ) : Screen n n where
  base _ := true
  row i j := decide (i ≠ j)
  sign := true
  oriented _ _ _ := rfl
  disjoint := by
    simp only [ne_eq,decide_eq_true_eq,not_not]
    intro i j k h g
    exact h.trans g.symm

theorem active (A : Finset (Fin n)) : (test n).active (term A) = A := by
  ext i
  simp [Screen.mem_active,test,term,positive]

theorem distinct (n : ℕ) : Function.Injective (term (n:=n)) := by
  intro A B he
  rw [← active A,he,active]

theorem goals_card (F : Finset (Finset (Fin n))) : Nat.card (goals F) = F.card := by
  rw [Nat.card_coe_set_eq,goals,Set.ncard_image_of_injective _ (distinct n),Set.ncard_coe_finset]

theorem input (i : Fin n) :
    Synthesis interpretation (inputs n) {fun x => x i} 0 := Synthesis.of_mem ⟨i,rfl⟩

theorem positive_cost (ha : A.Nonempty) :
    Synthesis interpretation (inputs n) {positive A} (A.card-1) := by
  induction A using Finset.induction_on with
  | empty => exact (not_nonempty_empty ha).elim
  | @insert i A hi ih =>
    rcases A.eq_empty_or_nonempty with rfl|hn
    · have hu : positive {i} = fun x => x i := by funext x; simp [positive]
      simpa [hu] using input i
    have he : positive (insert i A) = fun x => x i && positive A x := by
      funext x
      simp [positive]
    rw [he,card_insert_of_notMem hi]
    exact ((input i).and (ih hn)).mono Set.Subset.rfl Set.Subset.rfl
      (by have := card_pos.mpr hn; omega)

theorem term_cost (ha : A.Nonempty) :
    complexity interpretation (single (term A)) ≤ A.card := by
  have he : Synthesis interpretation (inputs n) {term A} A.card :=
    (positive_cost ha).not.mono Set.Subset.rfl Set.Subset.rfl (by have := card_pos.mpr ha; omega)
  exact he.complexity_le

theorem upper (hf : ∀ A ∈ F, A.Nonempty) : poolCost (goals F) ≤ ∑ A ∈ F, A.card := by
  let g := fun A : ↥F => term A.val
  have hh : goals F = Set.range g := by
    ext f
    simp [goals,g]
  rw [hh,← sum_attach]
  exact (Voting.range_cost g).trans (sum_le_sum fun A _ => term_cost (hf A.val A.property))

def incidence (F : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ A ∈ F, i ∈ A ∧ j ∈ A
  symm := ⟨fun _ _ ⟨he,A,ha,hi,hj⟩ => ⟨he.symm,A,ha,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem linked (F : Finset (Finset (Fin n))) : Linked (test n) (goals F) (incidence F) := by
  rintro i j ⟨_,A,ha,hi,hj⟩
  exact ⟨term A,⟨A,ha,rfl⟩,by rwa [active],by rwa [active]⟩

structure Clutter (F : Finset (Finset (Fin n))) : Prop where
  live : ∀ A ∈ F, A.Nonempty
  minimal : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B

theorem uniform (hd : 0 < d) (h : ∀ A ∈ F, A.card = d) : Clutter F :=
  ⟨fun A ha => card_pos.mp (hd.trans_eq (h A ha).symm),
    fun A ha B hb he => eq_of_subset_of_card_le he (by rw [h A ha,h B hb])⟩

namespace Clutter

variable (h : Clutter F)

include h

theorem demand : Demand (test n) (goals F) := by
  constructor
  · rintro _ ⟨A,_,rfl⟩
    simp [Screen.Wrong,test,term,positive]
  · rintro _ ⟨A,ha,rfl⟩
    rw [active]
    exact h.live _ ha
  · rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩
    rw [active,active]
    exact h.minimal A ha B hb

theorem price : ∃ p : SubmodPrice n 1, F.card + rank (incidence F) ≤ p.value (goals F) := by
  simpa only [goals_card] using h.demand.price (linked F)

theorem lower : F.card + rank (incidence F) ≤ poolCost (goals F) := by
  simpa only [goals_card] using h.demand.circuit (linked F)

theorem batch (N : ℕ) : N*(F.card + rank (incidence F)) ≤ batchCost (goals F) N := by
  simpa only [goals_card] using h.demand.batches (linked F) N

theorem maximum : ((F.card + rank (incidence F) : ℕ):ℝ) ≤ maximumPrice (goals F) := by
  simpa only [goals_card] using h.demand.max_price (linked F)

theorem sharp (he : ∑ A ∈ F, A.card ≤ F.card + rank (incidence F)) :
    poolCost (goals F) = ∑ A ∈ F, A.card ∧
    maximumPrice (goals F) = ∑ A ∈ F, (A.card:ℝ) ∧
    ∀ N, batchCost (goals F) N = N*(∑ A ∈ F, A.card) := by
  have hu := upper h.live
  refine ⟨le_antisymm hu (he.trans h.lower),le_antisymm ?_ ?_,fun N => ?_⟩
  · exact (Voting.maximum_cost _).trans (by exact_mod_cast hu)
  · exact le_trans (by exact_mod_cast he) h.maximum
  exact le_antisymm ((batchCost_upper _ _).trans (Nat.mul_le_mul_left _ hu))
    ((Nat.mul_le_mul_left _ he).trans (h.batch _))

end Clutter

end QGCT.Gap.Library.Arc.Products
