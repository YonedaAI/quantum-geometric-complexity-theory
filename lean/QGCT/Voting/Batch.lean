module

public import QGCT.Voting.Prices

/-!
# Finite-batch input substitution and composition

Transport a whole sequential execution along an arbitrary input map.
Every pool carries the same background wires, including all substituted
inputs. A noninjective substitution can enlarge intersections, so a free
discard operation restores the precise requested result after exchange.
No limit or rounding of the batch cost is required.
-/

@[expose] public section

noncomputable section

namespace QGCT.Voting

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {m n L N c : ℕ} {S T : Pool n} {W : Pool m}
  {A B : Multiset (Pool n)} {φ : BitString m → BitString n}

def transport (φ : BitString m → BitString n) (W : Pool m) (S : Pool n) : Pool m :=
  W ∪ (fun f => f ∘ φ) '' S

theorem transport_mono (φ : BitString m → BitString n) (W : Pool m) :
    Monotone (transport φ W) :=
  fun _ _ h => Set.union_subset_union Set.Subset.rfl (Set.image_mono h)

theorem transport_union (φ : BitString m → BitString n) (W : Pool m) (S T : Pool n) :
    transport φ W (S ∪ T) = transport φ W S ∪ transport φ W T := by
  unfold transport
  rw [Set.image_union]
  ext f
  simp only [Set.mem_union]
  tauto

theorem transport_move (hw : coordinates φ ⊆ W) (u : Move (Pool n)) (hu : u ∈ rules n) :
    Run (rules m) (u.take.map (transport φ W)) (u.give.map (transport φ W)) u.cost := by
  rcases (mem_rules _).mp hu with
    rfl | ⟨S, T, hs, rfl⟩ | ⟨S, T, rfl⟩ | ⟨S, o, v, hv, rfl⟩
  · have hi : transport φ W (inputs n) = W := by
      apply Set.union_eq_self_of_subset_right
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hw ⟨i, rfl⟩
    have he : transport φ W ∅ = W := by simp [transport]
    simp only [seed, Multiset.map_singleton, hi, he]
    exact .refl _
  · simp only [Batch.discard, Multiset.map_singleton]
    exact discard_run (transport_mono φ W hs)
  · simp only [exchange, Multiset.map_add, Multiset.map_singleton, transport_union]
    have hi : transport φ W (S ∩ T) ⊆ transport φ W S ∩ transport φ W T :=
      Set.subset_inter (transport_mono φ W Set.inter_subset_left)
        (transport_mono φ W Set.inter_subset_right)
    exact (exchange_run _ _).trans ((discard_run hi).left _)
  · simp only [Batch.gate, Multiset.map_singleton]
    have he : transport φ W (insert (applyGate o v) S) =
        insert (applyGate o (fun i => v i ∘ φ)) (transport φ W S) := by
      simp only [transport, Set.image_insert_eq, Set.union_insert]
      rfl
    rw [he]
    exact gate_run _ _ _ (fun i => Or.inr ⟨v i, hv i, rfl⟩)

theorem transport_run (hw : coordinates φ ⊆ W) (u : Run (rules n) A B c) :
    Run (rules m) (A.map (transport φ W)) (B.map (transport φ W)) c := by
  induction u with
  | refl => exact .refl _
  | cons u hu Z _ ih =>
    rw [Multiset.map_add] at ih ⊢
    exact ((transport_move hw u hu).right _).trans ih

theorem batch_extend (hw : coordinates φ ⊆ W) (T : Pool n) (N : ℕ) :
    Run (rules m) (N • {W}) (N • {transport φ W T}) (batchCost T N) := by
  have he : transport φ W ∅ = W := by simp [transport]
  simpa only [Multiset.map_nsmul, Multiset.map_singleton, he] using
    transport_run hw (produces_iff.mp (batchCost_spec T N))

theorem batch_substitution (φ : BitString m → BitString n) (T : Pool n) (N : ℕ) :
    batchCost ((fun f => f ∘ φ) '' T) N ≤ batchCost (coordinates φ) N + batchCost T N := by
  have h := (produces_iff.mp (batchCost_spec (coordinates φ) N)).trans
    (batch_extend Set.Subset.rfl T N)
  refine batchCost_le ⟨_, h, fun S hs => ?_⟩
  rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hs).2]
  exact Set.subset_union_right

theorem batch_singleton (φ : BitString m → BitString n) (f : BooleanFunction n) (N : ℕ) :
    batchCost {f ∘ φ} N ≤ batchCost (coordinates φ) N + batchCost {f} N := by
  simpa only [Set.image_singleton] using batch_substitution φ {f} N

theorem batch_union (S T : Pool n) (N : ℕ) :
    batchCost (S ∪ T) N ≤ batchCost S N + batchCost T N := by
  have h₁ := batch_extend (φ := id) (W := inputs n) Set.Subset.rfl S N
  have h₂ := batch_extend (φ := id) (W := transport id (inputs n) S)
    Set.subset_union_left T N
  have h := ((seed_run n).smul N).trans (h₁.trans h₂)
  rw [Nat.mul_zero, Nat.zero_add] at h
  refine batchCost_le ⟨_, h, fun U hu => ?_⟩
  rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hu).2]
  rintro f (hf | hf)
  · exact Or.inl (Or.inr ⟨f, hf, rfl⟩)
  · exact Or.inr ⟨f, hf, rfl⟩

theorem batch_range {ι : Type*} [Fintype ι] (v : ι → BooleanFunction n) (N : ℕ) :
    batchCost (Set.range v) N ≤ ∑ i, batchCost {v i} N := by
  have h (s : Finset ι) : batchCost (v '' (s : Set ι)) N ≤ ∑ i ∈ s, batchCost {v i} N := by
    induction s using Finset.induction_on with
    | empty =>
      have he : batchCost (∅ : Pool n) N ≤ 0 := batchCost_le (produces_iff.mpr (.refl _))
      simpa using he
    | @insert i s hi ih =>
      rw [coe_insert, Set.image_insert_eq, ← Set.singleton_union, sum_insert hi]
      exact (batch_union _ _ _).trans (Nat.add_le_add_left ih _)
  simpa using h univ

/-- All `N` copies of every vote can be combined in the very same batch. -/
theorem majority_batch (v : Fin L → BooleanFunction n) (N : ℕ) :
    batchCost {majority v} N ≤
      (∑ i, batchCost {v i} N) + N * (9*(L-1)+1) := by
  let φ := fun (x : BitString n) (i : Fin L) => v i x
  let f := majority (n := L) (fun i : Fin L => fun x => x i)
  apply (batch_singleton φ f N).trans
  apply Nat.add_le_add (batch_range v N)
  apply (batchCost_upper {f} N).trans
  apply Nat.mul_le_mul_left
  rw [← batchCost_one, singleton_cost_one]
  exact projection_majority L

theorem batch_complement (g : BooleanFunction n) (a : Bool) (N : ℕ) :
    batchCost {fun x => g x ^^ a} N ≤ batchCost {g} N + N := by
  cases a with
  | false => simp
  | true =>
    simp only [Bool.xor_true]
    have h := (produces_iff.mp (batchCost_spec {g} N)).trans
      ((gate_run {g} .not (fun _ => g) (fun _ => rfl)).smul N)
    rw [Nat.mul_one] at h
    refine batchCost_le ⟨_, h, fun S hs => ?_⟩
    rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hs).2]
    exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)

theorem shifted_batch (g : BooleanFunction n) (a : BitString n) (b : Bool) (N : ℕ) :
    batchCost {fun x => g (Masking.shift a x) ^^ b} N ≤ batchCost {g} N + N * (n+1) := by
  apply (batch_complement (g ∘ Masking.shift a) b N).trans
  have he := batch_singleton (Masking.shift a) g N
  have hl := (batchCost_upper _ N).trans (Nat.mul_le_mul_left N (shift_coordinates a))
  rw [Nat.mul_add, Nat.mul_one]
  omega

end QGCT.Voting
