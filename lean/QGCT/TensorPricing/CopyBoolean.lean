module

public import QGCT.TensorPricing.CopyShared

/-!
# Boolean copying, deletion and dependency on two sites

Partition initial labels into the private labels of each site and the
shared labels. Among private labels, group together exactly those bits that
must appear at the opposite site. The exact worst-case increase counts
these two groups, regardless of what else is kept or deleted.

For a general deterministic transformation, universal price nonincrease
can be tested by changing one input coordinate at a time.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

universe u

variable {K E : Type*} [Field K] [PseudoMetricSpace E]

/-- A coordinate is essential if two assignments differing only there
can be distinguished at the output. -/
def DependsAt {I U C : Type*} (f : (I → U) → C) (i : I) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

/-- A finite tuple can be changed one coordinate at a time. -/
theorem constant_iff_no_dependency {I U C : Type*} [Fintype I] (f : (I → U) → C) :
    (∀ x y, f x = f y) ↔ ∀ i, ¬ DependsAt f i := by
  classical
  constructor
  · rintro he _ ⟨x,y,_,hn⟩
    exact hn (he x y)
  · intro hd x y
    have hs : ∀ s : Finset I, f x = f (fun i => if i ∈ s then y i else x i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s _ ih =>
        refine ih.trans ?_
        by_contra hn
        exact hd i ⟨_, _, fun j hj => by simp [hj], hn⟩
    simpa using hs univ

variable {S A B C D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

/-- No private input bit may be essential to the remote output. A shared
input bit can be essential to either output. -/
theorem boolean_nonincrease_iff (a b : E) (hab : 0 < dist a b)
    [DecidableEq A] [DecidableEq B]
    (f : S → (A → Bool) → (B → Bool) → C) (g : S → (A → Bool) → (B → Bool) → D) :
    (∀ p ∈ sharedGains a b (fun s => deterministicProcess K (f s) (g s)), p ≤ 0) ↔
      ∀ s, (∀ x j, ¬ DependsAt (f s x) j) ∧
        (∀ y i, ¬ DependsAt (fun x => g s x y) i) := by
  rw [shared_deterministic_nonincrease_iff a b hab]
  apply forall_congr'
  intro s
  constructor
  · rintro ⟨hf,hg⟩
    exact ⟨fun x => (constant_iff_no_dependency _).mp (hf x),
      fun y => (constant_iff_no_dependency _).mp (fun x z => hg x z y)⟩
  · rintro ⟨hf,hg⟩
    exact ⟨fun x => (constant_iff_no_dependency _).mpr (hf x),
      fun x z y => (constant_iff_no_dependency _).mpr (hg y) x z⟩

omit [Fintype A] [DecidableEq C] in
theorem range_card_of_surjective (h : A → C) (hs : Function.Surjective h)
    [Fintype (Set.range h)] : Fintype.card (Set.range h) = Fintype.card C :=
  Fintype.card_congr (Equiv.ofBijective (Subtype.val : Set.range h → C)
    ⟨Subtype.val_injective, fun c => ⟨⟨c, hs c⟩, rfl⟩⟩)

/-- Crossing groups have bit-index sets `I` and `J`. The other private
labels, and any retained or deleted labels, have no effect on this maximum. -/
theorem boolean_copy_greatest_gain [Nonempty A] [Nonempty B]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (a b : E)
    (f : S → ((I → Bool) × A) → C) (g : S → ((J → Bool) × B) → D) :
    IsGreatest (sharedGains a b (fun s => exchangeProcess K (f s)
      (Prod.fst : ((I → Bool) × A) → (I → Bool))
      (Prod.fst : ((J → Bool) × B) → (J → Bool)) (g s)))
      (dist a b * (Fintype.card I + (Fintype.card J : ℝ))) := by
  obtain ⟨x⟩ := ‹Nonempty A›
  obtain ⟨y⟩ := ‹Nonempty B›
  have hx : Function.Surjective (Prod.fst : ((I → Bool) × A) → (I → Bool)) :=
    fun i => ⟨(i,x), rfl⟩
  have hy : Function.Surjective (Prod.fst : ((J → Bool) × B) → (J → Bool)) :=
    fun j => ⟨(j,y), rfl⟩
  have ht := sharedExchange_fixed_greatest_gain (K := K) a b f
    (Prod.fst : ((I → Bool) × A) → (I → Bool))
    (Prod.fst : ((J → Bool) × B) → (J → Bool)) g
  rw [range_card_of_surjective _ hx, range_card_of_surjective _ hy] at ht
  simpa only [Fintype.card_fun, Fintype.card_bool, bits_pow, bits_two, mul_one] using ht

omit [Fintype A] in
theorem nonconstant_bool_surjective (h : A → Bool) (hne : ∃ i j, h i ≠ h j) :
    Function.Surjective h := by
  obtain ⟨i,j,hij⟩ := hne
  intro b
  by_cases hi : h i = b
  · exact ⟨i,hi⟩
  · refine ⟨j, ?_⟩
    cases b <;> cases hi' : h i <;> cases hj' : h j <;> simp_all

/-- A nonconstant predicate costs exactly one bit times distance, regardless
of how many private input bits it reads or what remains at the sender. -/
theorem predicate_greatest_gain {U : Type u} [Fintype U] (a b : E)
    (f : U → C) (h : U → Bool) (hne : ∃ i j, h i ≠ h j) :
    IsGreatest {p | ∃ (X : Type u) (Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (M : Matrix (U × X) Y K), 0 < M.rank ∧
        p = twoSitePrice a b (sendLabel f h M) - twoSitePrice a b M} (dist a b) := by
  have hs := nonconstant_bool_surjective h hne
  have : Nonempty U := ⟨hne.choose⟩
  have ht := sendLabel_greatest_gain (K := K) a b f h
  rwa [range_card_of_surjective _ hs, Fintype.card_bool, bits_two, mul_one] at ht

end QGCT.TensorPricing
