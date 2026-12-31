module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Equiv.Sigma

/-!
# Finite recognition by low-order Boolean intersections

A labelled family of predicates on a finite set gives one binary signature
per point. Its positive moments count the points where all predicates in a
given finite subfamily hold. If the first `k` orders agree but some higher
order differs, both samples must have at least `2 ^ k` points.

Consequently below that threshold the moments determine the signatures
with multiplicity, including when the label type itself is infinite.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace QGCT.GeometricComplexity

variable {X Y L : Type*}

/-- Number of rows in `U` satisfying every label in `S`. -/
def jointCount (f : X → L → Bool) (U : Finset X) (S : Finset L) : ℕ :=
  (U.filter fun x => ∀ l ∈ S, f x l = true).card

@[simp] theorem jointCount_empty (f : X → L → Bool) (U : Finset X) :
    jointCount f U ∅ = U.card := by simp [jointCount]

theorem jointCount_le (f : X → L → Bool) (U : Finset X) (S : Finset L) :
    jointCount f U S ≤ U.card := card_filter_le _ _

theorem jointCount_pos [DecidableEq L] (f : X → L → Bool) (U : Finset X)
    (l : L) (S : Finset L) :
    jointCount f (U.filter fun x => f x l = true) S = jointCount f U (insert l S) := by
  simp [jointCount, filter_filter]

theorem jointCount_split (f : X → L → Bool) (U : Finset X) (l : L) (S : Finset L) :
    jointCount f (U.filter fun x => f x l = true) S +
    jointCount f (U.filter fun x => f x l ≠ true) S = jointCount f U S := by
  unfold jointCount
  simpa only [filter_filter, and_comm] using
    (card_filter_add_card_filter_not
      (s := U.filter fun x => ∀ j ∈ S, f x j = true) fun x => f x l = true)

/-- A smallest differing moment has an immediate predecessor on which the
two counts agree. This makes the disagreement survive *both* restrictions
at a single label. -/
private theorem exists_split [DecidableEq L] (f : X → L → Bool) (g : Y → L → Bool)
    (U : Finset X) (V : Finset Y) (hcard : U.card = V.card)
    (hdiff : ∃ S, jointCount f U S ≠ jointCount g V S) :
    ∃ l S, jointCount f U S = jointCount g V S ∧
      jointCount f U (insert l S) ≠ jointCount g V (insert l S) := by
  classical
  have hex : ∃ n, ∃ S : Finset L, S.card = n ∧ jointCount f U S ≠ jointCount g V S := by
    obtain ⟨S, hS⟩ := hdiff
    exact ⟨S.card, S, rfl, hS⟩
  obtain ⟨S, hsize, hS⟩ := Nat.find_spec hex
  have hne : S.Nonempty := by
    apply ne_empty_iff_nonempty.mp
    rintro rfl
    simp [hcard] at hS
  obtain ⟨l, hl⟩ := hne
  refine ⟨l, S.erase l, ?_, by rwa [insert_erase hl]⟩
  by_contra he
  have hmin := Nat.find_min' hex ⟨S.erase l, rfl, he⟩
  rw [← hsize] at hmin
  exact (card_erase_lt_of_mem hl).not_ge hmin

/-- Exponential lower bound for unequal samples agreeing on all positive
moments through order `k`. The order-zero condition equates the sample sizes. -/
theorem two_pow_le_card_of_jointCount_ne (f : X → L → Bool) (g : Y → L → Bool)
    (U : Finset X) (V : Finset Y) (k : ℕ)
    (hlow : ∀ S : Finset L, S.card ≤ k → jointCount f U S = jointCount g V S)
    (hdiff : ∃ S, jointCount f U S ≠ jointCount g V S) :
    2 ^ k ≤ U.card := by
  classical
  have hcard : U.card = V.card := by simpa using hlow ∅ (by simp)
  induction k generalizing U V with
  | zero =>
    obtain ⟨S, hS⟩ := hdiff
    have hf := jointCount_le f U S
    have hg := jointCount_le g V S
    simp only [Nat.pow_zero]
    omega
  | succ k ih =>
    obtain ⟨l, S, he, hne⟩ := exists_split f g U V hcard hdiff
    have hp (T : Finset L) (ht : T.card ≤ k) :
        jointCount f (U.filter fun x => f x l = true) T =
        jointCount g (V.filter fun y => g y l = true) T := by
      rw [jointCount_pos, jointCount_pos]
      exact hlow _ (le_trans (card_insert_le _ _) (Nat.succ_le_succ ht))
    have hn (T : Finset L) (ht : T.card ≤ k) :
        jointCount f (U.filter fun x => f x l ≠ true) T =
        jointCount g (V.filter fun y => g y l ≠ true) T := by
      have hf := jointCount_split f U l T
      have hg := jointCount_split g V l T
      rw [hp T ht, hlow _ (Nat.le_succ_of_le ht)] at hf
      exact Nat.add_left_cancel (hf.trans hg.symm)
    rw [← jointCount_pos, ← jointCount_pos] at hne
    have hne' : jointCount f (U.filter fun x => f x l ≠ true) S ≠
        jointCount g (V.filter fun y => g y l ≠ true) S := by
      have hf := jointCount_split f U l S
      have hg := jointCount_split g V l S
      omega
    have bp := ih _ _ hp ⟨S, hne⟩ (by simpa using hp ∅ (by simp))
    have bn := ih _ _ hn ⟨S, hne'⟩ (by simpa using hn ∅ (by simp))
    rw [Nat.pow_succ, Nat.mul_two, ← card_filter_add_card_filter_not (s := U) (fun x => f x l = true)]
    exact Nat.add_le_add bp bn

/-- Low-order equality below the threshold implies equality at every order. -/
theorem jointCount_eq_of_card_lt (f : X → L → Bool) (g : Y → L → Bool)
    (U : Finset X) (V : Finset Y) (k : ℕ) (hsize : U.card < 2 ^ k)
    (hlow : ∀ S : Finset L, S.card ≤ k → jointCount f U S = jointCount g V S)
    (S : Finset L) : jointCount f U S = jointCount g V S := by
  by_contra hne
  exact hsize.not_ge (two_pow_le_card_of_jointCount_ne f g U V k hlow ⟨S, hne⟩)


/-- Positive moments suffice for arbitrary finite patterns, including zeroes. -/
theorem patternCount_eq_of_jointCount_eq (f : X → L → Bool) (g : Y → L → Bool)
    (U : Finset X) (V : Finset Y) (h : ∀ S, jointCount f U S = jointCount g V S)
    (b : L → Bool) (T : Finset L) :
    (U.filter fun x => ∀ l ∈ T, f x l = b l).card =
    (V.filter fun y => ∀ l ∈ T, g y l = b l).card := by
  classical
  induction T using Finset.induction_on generalizing U V with
  | empty => simpa using h ∅
  | @insert l T _ ih =>
    simp only [forall_mem_insert, ← filter_filter]
    apply ih
    intro S
    cases hbl : b l with
    | true => rw [jointCount_pos, jointCount_pos, h]
    | false =>
      have hf := jointCount_split f U l S
      have hg := jointCount_split g V l S
      rw [jointCount_pos, h, h] at hf
      rw [jointCount_pos] at hg
      simpa using Nat.add_left_cancel (hf.trans hg.symm)

/-- On a finite sample one can isolate any signature by finitely many tests,
even when infinitely many labels are available. -/
private theorem finite_tests (f : X → L → Bool) (U : Finset X) (b : L → Bool) :
    ∃ T : Finset L, ∀ x ∈ U, (∀ l ∈ T, f x l = b l) → f x = b := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x U _ ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases he : f x = b
    · refine ⟨T, ?_⟩
      intro y hy h
      rcases mem_insert.mp hy with rfl | hy
      · exact he
      · exact hT y hy h
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp he
      refine ⟨insert l T, ?_⟩
      intro y hy h
      rcases mem_insert.mp hy with rfl | hy
      · exact (hl (h l (mem_insert_self _ _))).elim
      · exact hT y hy fun i hi => h i (mem_insert_of_mem hi)

open scoped Classical in
/-- Recover the full multiplicity of a signature from its positive moments. -/
theorem fiberCard_eq_of_jointCount_eq [Fintype X] [Fintype Y]
    (f : X → L → Bool) (g : Y → L → Bool)
    (h : ∀ S, jointCount f univ S = jointCount g univ S) (b : L → Bool) :
    Fintype.card {x // f x = b} = Fintype.card {y // g y = b} := by
  classical
  obtain ⟨T, hT⟩ := finite_tests f univ b
  obtain ⟨W, hW⟩ := finite_tests g univ b
  have hf : (univ.filter fun x => f x = b) =
      (univ.filter fun x => ∀ l ∈ T ∪ W, f x l = b l) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun he i _ => congrFun he i, fun he =>
      hT x (mem_univ _) fun i hi => he i (mem_union_left _ hi)⟩
  have hg : (univ.filter fun y => g y = b) =
      (univ.filter fun y => ∀ l ∈ T ∪ W, g y l = b l) := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun he i _ => congrFun he i, fun he =>
      hW y (mem_univ _) fun i hi => he i (mem_union_right _ hi)⟩
  rw [Fintype.card_subtype, Fintype.card_subtype, hf, hg]
  exact patternCount_eq_of_jointCount_eq f g univ univ h b (T ∪ W)

/-- The recognition theorem allows distinct finite sample spaces. The empty
test in `hlow` already ensures their cardinalities agree. -/
theorem exists_equiv_of_jointCount_eq [Fintype X] [Fintype Y]
    (f : X → L → Bool) (g : Y → L → Bool) (k : ℕ) (hsize : Fintype.card X < 2 ^ k)
    (hlow : ∀ S : Finset L, S.card ≤ k → jointCount f univ S = jointCount g univ S) :
    ∃ e : X ≃ Y, ∀ x, f x = g (e x) := by
  classical
  have hall := jointCount_eq_of_card_lt f g univ univ k (by simpa) hlow
  let e (b : L → Bool) : {x // f x = b} ≃ {y // g y = b} :=
    Fintype.equivOfCardEq (fiberCard_eq_of_jointCount_eq f g hall b)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
  intro x
  exact (e (f x) ⟨x, rfl⟩).property.symm

theorem jointCount_eq_of_equiv [Fintype X] [Fintype Y]
    (f : X → L → Bool) (g : Y → L → Bool) (e : X ≃ Y) (he : ∀ x, f x = g (e x))
    (S : Finset L) : jointCount f univ S = jointCount g univ S := by
  apply card_equiv e
  intro x
  simp [he x]

end QGCT.GeometricComplexity
