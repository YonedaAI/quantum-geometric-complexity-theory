module

public import QGCT.Gap.CutGate

/-!
# Exact gate elimination through unrestricted pool exchanges

The projected pool of an intersection is contained in the
intersection of the projected pools. A free discard therefore
restores the required state after each exchange. The monotone
coverage charge is submodular and survives the same exchange.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

variable {w : Op → ℕ} {b c : ℕ} {A B : Multiset (Pool n)}

def bill (ρ : BitString m → BitString n) (A : Multiset (Pool n)) : ℕ :=
  (A.map fun S => (paid ρ S).card).sum

@[simp] theorem bill_single (ρ : BitString m → BitString n) (S : Pool n) :
    bill ρ {S} = (paid ρ S).card := by simp [bill]

@[simp] theorem bill_add (ρ : BitString m → BitString n) (A B : Multiset (Pool n)) :
    bill ρ (A+B) = bill ρ A + bill ρ B := by simp [bill]

@[simp] theorem bill_copies (ρ : BitString m → BitString n) (S : Pool n) (N : ℕ) :
    bill ρ (N • {S}) = N*(paid ρ S).card := by
  simp [bill,Multiset.map_nsmul,Multiset.sum_nsmul]

theorem reduce_move (hρ : Simple ρ) (hand : b ≤ w .and) (hor : b ≤ w .or)
    (u : Move (Pool n)) (hu : u ∈ weightedRules w n) :
    ∃ r, Run (weightedRules w m) (u.take.map (project ρ)) (u.give.map (project ρ)) r ∧
      r+b*bill ρ u.give ≤ u.cost+b*bill ρ u.take := by
  rcases (mem_weightedRules _ _).mp hu with
    rfl | ⟨S,T,he,rfl⟩ | ⟨S,T,rfl⟩ | ⟨S,o,v,hv,rfl⟩
  · simp only [seed,Multiset.map_singleton,project_empty,bill_single,paid_empty,paid_inputs]
    exact ⟨_,(weighted_seed_run _ _).trans (weighted_discard_run _ (project_inputs hρ)),le_rfl⟩
  · simp only [Batch.discard,Multiset.map_singleton,bill_single]
    exact ⟨_,weighted_discard_run _ (project_mono _ he),
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card (paid_mono _ he))) _⟩
  · simp only [exchange,Multiset.map_singleton,Multiset.map_add,project_union,bill_single,bill_add]
    have hi : project ρ (S ∩ T) ⊆ project ρ S ∩ project ρ T :=
      Set.subset_inter (project_mono _ Set.inter_subset_left)
        (project_mono _ Set.inter_subset_right)
    exact ⟨_,(weighted_exchange_run _ _ _).trans ((weighted_discard_run _ hi).left _),
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (paid_square _ _ _)) _⟩
  simp only [weightedGate,Multiset.map_singleton,bill_single]
  exact gate_savings ρ hand hor S o v hv

theorem reduce_run (hρ : Simple ρ) (hand : b ≤ w .and) (hor : b ≤ w .or)
    (h : Run (weightedRules w n) A B c) :
    ∃ r, Run (weightedRules w m) (A.map (project ρ)) (B.map (project ρ)) r ∧
      r+b*bill ρ B ≤ c+b*bill ρ A := by
  induction h with
  | refl => exact ⟨_,.refl _,le_rfl⟩
  | cons u hu Z _ ih =>
    obtain ⟨s,hs,he⟩ := ih
    obtain ⟨t,ht,hf⟩ := reduce_move hρ hand hor u hu
    rw [Multiset.map_add] at hs ⊢
    rw [bill_add,Nat.mul_add] at he ⊢
    exact ⟨_,(ht.right _).trans hs,by omega⟩

theorem weighted (hρ : Simple ρ) (hand : b ≤ w .and) (hor : b ≤ w .or)
    (S : Pool n) (N : ℕ) :
    cost (weightedRules w m) ∅ (project ρ S) N + b*(N*(paid ρ S).card) ≤
      cost (weightedRules w n) ∅ S N := by
  obtain ⟨_,hr,he⟩ := reduce_run hρ hand hor (cost_spec (weighted_access w n) S N)
  simp only [Multiset.map_nsmul,Multiset.map_singleton,project_empty] at hr
  simp only [bill_copies,paid_empty,card_empty,Nat.mul_zero,Nat.add_zero] at he
  exact (Nat.add_le_add_right (cost_le hr) _).trans he

theorem batch (hρ : Simple ρ) (S : Pool n) (N : ℕ) :
    batchCost (project ρ S) N + N*(paid ρ S).card ≤ batchCost S N := by
  rw [batchCost_eq,batchCost_eq]
  have hu := weighted (w := fun _ => 1) (b := 1) hρ le_rfl le_rfl S N
  rw [Nat.one_mul] at hu
  exact hu

theorem ordinary (hρ : Simple ρ) (S : Pool n) :
    poolCost (project ρ S) + (paid ρ S).card ≤ poolCost S := by
  simpa only [batchCost_one,Nat.one_mul] using batch hρ S 1

theorem price (hρ : Simple ρ) (S : Pool n) :
    maximumPrice (project ρ S) + ((paid ρ S).card:ℝ) ≤ maximumPrice S := by
  apply le_of_tendsto_of_tendsto ((average_tendsto_price _).add tendsto_const_nhds)
    (average_tendsto_price _)
  filter_upwards [Filter.eventually_gt_atTop 0] with N hn
  change (batchCost (project ρ S) N:ℝ)/N + _ ≤ (batchCost S N:ℝ)/N
  rw [add_comm,add_div_eq_mul_add_div _ _ (Nat.cast_pos.mpr hn).ne',mul_comm,add_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast batch hρ S N

theorem singleton_batch (hρ : Simple ρ) (hl : Live ρ f) (N : ℕ) :
    batchCost {f ∘ ρ} N + N*(paid ρ {f}).card ≤ batchCost {f} N := by
  simpa only [project_singleton hl] using batch hρ {f} N

theorem direction (hl : Live ρ f) : paid ρ {f} = (support f).filter (Pinned ρ) := by
  ext i
  simp [mem_paid,Started,hl,and_comm]

end QGCT.Gap.Slices.Cut
