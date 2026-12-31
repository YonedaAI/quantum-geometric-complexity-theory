module

public import QGCT.Gap.GuardDropGate

/-!
# Batch lower bounds retaining the constant outputs

The union of the projected pools is exactly the projection
of the union. A discard handles the intersection. The two
kinds of credit form a coverage function, so the simulation
also works in the presence of arbitrary free exchanges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Drop

variable {ρ : BitString r → BitString n} {a b : BitString n}
  {S V : Pool n} {x y : Wire n} {j : Option (Wire n)}


open Filter Topology
variable {A B : Multiset (Pool n)} {c : ℕ}

def bill (ρ : BitString r → BitString n) (a b : BitString n) (A : Multiset (Pool n)) :=
  (A.map fun S => (credits ρ a b S).card).sum

@[simp] theorem bill_single (ρ : BitString r → BitString n) (a b : BitString n) (S : Pool n) :
    bill ρ a b {S} = (credits ρ a b S).card := by simp [bill]

@[simp] theorem bill_add (ρ : BitString r → BitString n) (a b : BitString n) (A B : Multiset (Pool n)) :
    bill ρ a b (A+B) = bill ρ a b A + bill ρ a b B := by simp [bill]

@[simp] theorem bill_copies (ρ : BitString r → BitString n) (a b : BitString n)
    (S : Pool n) (N : ℕ) : bill ρ a b (N • {S}) = N*(credits ρ a b S).card := by
  simp [bill,Multiset.map_nsmul,Multiset.sum_nsmul]

theorem move (h : Minor ρ) (ha : Agree ρ a b) (u : Move (Pool n)) (hu : u ∈ rules n) :
    ∃ d, Run (rules r) (u.take.map (kept ρ)) (u.give.map (kept ρ)) d ∧
      d + bill ρ a b u.give ≤ u.cost + bill ρ a b u.take := by
  rcases (mem_rules _).mp hu with rfl | ⟨S,V,he,rfl⟩ | ⟨S,V,rfl⟩ | ⟨S,o,v,hv,rfl⟩
  · simp only [seed,Multiset.map_singleton,kept_empty,bill_single,credits_empty,credits_inputs ha]
    exact ⟨_,(seed_run _).trans (discard_run (kept_inputs h)),le_rfl⟩
  · simp only [Batch.discard,Multiset.map_singleton,bill_single]
    exact ⟨_,discard_run (kept_mono _ he),
      Nat.add_le_add_left (card_le_card (credits_mono _ _ _ he)) _⟩
  · simp only [exchange,Multiset.map_singleton,Multiset.map_add,kept_union,bill_single,bill_add]
    have hi : kept ρ (S ∩ V) ⊆ kept ρ S ∩ kept ρ V :=
      Set.subset_inter (kept_mono _ Set.inter_subset_left)
        (kept_mono _ Set.inter_subset_right)
    exact ⟨_,(exchange_run _ _).trans ((discard_run hi).left _),
      Nat.add_le_add_left (square _ _ _ _ _) _⟩
  simp only [Batch.gate,Multiset.map_singleton,bill_single]
  exact gate ρ a b S o v hv

theorem run (h : Minor ρ) (ha : Agree ρ a b) (hs : Run (rules n) A B c) :
    ∃ d, Run (rules r) (A.map (kept ρ)) (B.map (kept ρ)) d ∧
      d + bill ρ a b B ≤ c + bill ρ a b A := by
  induction hs with
  | refl => exact ⟨_,.refl _,le_rfl⟩
  | cons u hu Z _ ih =>
    obtain ⟨s,hs,he⟩ := ih
    obtain ⟨t,ht,hf⟩ := move h ha u hu
    rw [Multiset.map_add] at hs ⊢
    rw [bill_add] at he ⊢
    exact ⟨_,(ht.right _).trans hs,by omega⟩

theorem batch (h : Minor ρ) (ha : Agree ρ a b) (S : Pool n) (N : ℕ) :
    batchCost (kept ρ S) N + N*(credits ρ a b S).card ≤ batchCost S N := by
  obtain ⟨_,hr,he⟩ := run h ha (produces_iff.mp (batchCost_spec S N))
  simp only [Multiset.map_nsmul,Multiset.map_singleton,kept_empty] at hr
  simp only [bill_copies,credits_empty,card_empty,Nat.mul_zero,Nat.add_zero] at he
  exact (Nat.add_le_add_right (batchCost_le (produces_iff.mpr hr)) _).trans he

theorem price (h : Minor ρ) (ha : Agree ρ a b) (S : Pool n) :
    maximumPrice (kept ρ S) + ((credits ρ a b S).card:ℝ) ≤ maximumPrice S := by
  apply le_of_tendsto_of_tendsto ((average_tendsto_price _).add tendsto_const_nhds)
    (average_tendsto_price _)
  filter_upwards [Filter.eventually_gt_atTop 0] with N hn
  change (batchCost (kept ρ S) N:ℝ)/N + _ ≤ (batchCost S N:ℝ)/N
  rw [add_comm,add_div_eq_mul_add_div _ _ (Nat.cast_pos.mpr hn).ne',mul_comm,add_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast batch h ha S N

end Drop

end QGCT.Gap.PairTests.Isolation.Guard
