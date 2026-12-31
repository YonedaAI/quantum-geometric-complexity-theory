module

public import QGCT.Voting.ClassSize
public import QGCT.Voting.Majority

/-!
# Input substitution for submodular prices

First supply the substituted input coordinates as a shared pool. The
increase in price after substitution is then an admissible price on the
original input arity. Substitutions need not be injective or surjective.
The argument uses only inclusion for the image of an intersection.
-/

@[expose] public section

noncomputable section

namespace QGCT.Voting

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {m n b : ℕ}

/-- The coordinate functions needed for an input substitution. -/
def coordinates (φ : BitString m → BitString n) : Pool m :=
  Set.range fun i x => φ x i

def extend (φ : BitString m → BitString n) (T : Pool n) : Pool m :=
  coordinates φ ∪ (fun f => f ∘ φ) '' T

theorem extend_mono (φ : BitString m → BitString n) : Monotone (extend φ) :=
  fun _ _ h => Set.union_subset_union Set.Subset.rfl (Set.image_mono h)

theorem extend_free (φ : BitString m → BitString n) :
    extend φ (inputs n) = coordinates φ := by
  apply Set.union_eq_self_of_subset_right
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨i, rfl⟩

theorem extend_union (φ : BitString m → BitString n) (S T : Pool n) :
    extend φ (S ∪ T) = extend φ S ∪ extend φ T := by
  unfold extend
  rw [Set.image_union]
  ext f
  simp only [Set.mem_union]
  tauto

theorem extend_insert (φ : BitString m → BitString n) (S : Pool n) (f : BooleanFunction n) :
    extend φ (insert f S) = insert (f ∘ φ) (extend φ S) := by
  simp only [extend, Set.image_insert_eq, Set.union_insert]

theorem extend_base (p : SubmodPrice m b) (φ : BitString m → BitString n) (S : Pool n) :
    p.value (coordinates φ) ≤ p.value (extend φ S) := p.mono Set.subset_union_left

def pullback (p : SubmodPrice m b) (φ : BitString m → BitString n) : SubmodPrice n b where
  value S := p.value (extend φ S) - p.value (coordinates φ)
  mono _ _ h := Nat.sub_le_sub_right (p.mono (extend_mono φ h)) _
  free := by simp [extend_free]
  submod S T := by
    have h := p.submod (extend φ S) (extend φ T)
    have hu := p.mono (show extend φ (S ∩ T) ⊆ extend φ S ∩ extend φ T from
      Set.subset_inter (extend_mono φ Set.inter_subset_left)
        (extend_mono φ Set.inter_subset_right))
    have hl := extend_base p φ (S ∩ T)
    have hr := extend_base p φ (S ∪ T)
    rw [extend_union] at hr ⊢
    omega
  step S o v hv := by
    rw [extend_insert]
    have h := p.step (extend φ S) o (fun i => v i ∘ φ)
      (fun i => Or.inr ⟨v i, hv i, rfl⟩)
    change p.value (insert (applyGate o v ∘ φ) (extend φ S)) ≤ p.value (extend φ S) + b at h
    omega

theorem pullback_bound (p : SubmodPrice m b) (φ : BitString m → BitString n)
    (T : Pool n) :
    p.value ((fun f => f ∘ φ) '' T) ≤ p.value (coordinates φ) + (pullback p φ).value T := by
  apply (p.mono (show (fun f => f ∘ φ) '' T ⊆ extend φ T from Set.subset_union_right)).trans
  exact (Nat.add_sub_of_le (extend_base p φ T)).symm.le

theorem pullback_singleton (p : SubmodPrice m b) (φ : BitString m → BitString n)
    (f : BooleanFunction n) :
    p.value {f ∘ φ} ≤ p.value (coordinates φ) + (pullback p φ).value {f} := by
  simpa only [Set.image_singleton] using pullback_bound p φ {f}

theorem maximum_substitution (φ : BitString m → BitString n) (T : Pool n) :
    Batch.maximumPrice ((fun f => f ∘ φ) '' T) ≤
      Batch.maximumPrice (coordinates φ) + Batch.maximumPrice T := by
  obtain ⟨b, hb, p, hp⟩ := Batch.maximumPrice_attained ((fun f => f ∘ φ) '' T)
  rw [← hp]
  apply le_trans _ (add_le_add (Batch.price_le_maximum p hb (coordinates φ))
    (Batch.price_le_maximum (pullback p φ) hb T))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast pullback_bound p φ T) (Nat.cast_nonneg b)

theorem maximum_singleton (φ : BitString m → BitString n) (f : BooleanFunction n) :
    Batch.maximumPrice {f ∘ φ} ≤
      Batch.maximumPrice (coordinates φ) + Batch.maximumPrice {f} := by
  simpa only [Set.image_singleton] using maximum_substitution φ {f}

theorem price_union (p : SubmodPrice n b) (S T : Pool n) :
    p.value (S ∪ T) ≤ p.value S + p.value T :=
  (Nat.le_add_right _ _).trans (p.submod S T)

theorem price_range {ι : Type*} [Fintype ι] (p : SubmodPrice n b)
    (v : ι → BooleanFunction n) :
    p.value (Set.range v) ≤ ∑ i, p.value {v i} := by
  have h (s : Finset ι) : p.value (v '' (s : Set ι)) ≤ ∑ i ∈ s, p.value {v i} := by
    induction s using Finset.induction_on with
    | empty =>
      have hl := p.mono (Set.empty_subset (inputs n))
      rw [p.free] at hl
      simpa using hl
    | @insert i s hi ih =>
      rw [coe_insert, Set.image_insert_eq, ← Set.singleton_union, sum_insert hi]
      exact (price_union p _ _).trans (Nat.add_le_add_left ih _)
  simpa using h univ

theorem maximum_range {ι : Type*} [Fintype ι] (v : ι → BooleanFunction n) :
    Batch.maximumPrice (Set.range v) ≤ ∑ i, Batch.maximumPrice {v i} := by
  obtain ⟨b, hb, p, hp⟩ := Batch.maximumPrice_attained (Set.range v)
  rw [← hp]
  apply le_trans _ (sum_le_sum (s := univ) fun i _ => Batch.price_le_maximum p hb {v i})
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast price_range p v) (Nat.cast_nonneg b)

theorem maximum_cost (T : Pool n) : Batch.maximumPrice T ≤ poolCost T := by
  obtain ⟨b, hb, p, hp⟩ := Batch.maximumPrice_attained T
  rw [← hp, div_le_iff₀ (show (0:ℝ) < b by exact_mod_cast hb)]
  exact_mod_cast (show p.value T ≤ poolCost T * b from p.value_le T)

theorem maximum_complexity (f : BooleanFunction n) :
    Batch.maximumPrice {f} ≤ complexity interpretation (single f) := by
  rw [← optimalPrice_singleton]
  exact maximum_cost _

end QGCT.Voting
