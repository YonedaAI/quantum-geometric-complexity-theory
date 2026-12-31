module

public import QGCT.Transfer.Prices
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Tests of a collection of Boolean functions

The test d(t) is the fraction of the whole Boolean function space that
lies in A and leaves it under translation by t. The product test is
conditional only through two membership indicators. We never divide by
the size of A, which may be empty.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Cslib Finset

namespace QGCT.Coverage

variable {n : ℕ}

abbrev Fn := BooleanFunction
def plus (f g : Fn n) : Fn n := fun x => f x ^^ g x
def meet (f g : Fn n) : Fn n := fun x => f x && g x
def negMeet (f g : Fn n) : Fn n := fun x => !(f x && g x)
def coord (i : Fin n) : Fn n := fun x => x i

lemma plus_assoc (f g h : Fn n) : plus (plus f g) h = plus f (plus g h) :=
  funext fun _ => Bool.xor_assoc _ _ _

lemma plus_comm (f g : Fn n) : plus f g = plus g f := funext fun _ => Bool.xor_comm _ _

@[simp] lemma plus_cancel (f g : Fn n) : plus (plus f g) g = f := by
  funext x
  simp [plus]

@[simp] lemma plus_self (f : Fn n) : plus f f = (fun _ => false) := by
  funext x
  simp [plus]

lemma negMeet_eq (f g : Fn n) : negMeet f g = plus (meet f g) (fun _ => true) := by
  funext x
  simp [negMeet, plus, meet]

lemma four_products (g h t u : Fn n) :
    meet t u = plus (plus (meet g h) (meet (plus g t) h))
      (plus (meet g (plus h u)) (meet (plus g t) (plus h u))) := by
  funext x
  simp only [meet, plus]
  cases g x <;> cases h x <;> cases t x <;> cases u x <;> rfl

def shift (t : Fn n) : Equiv.Perm (Fn n) :=
  ⟨fun z => plus z t, fun z => plus z t, fun z => plus_cancel z t, fun z => plus_cancel z t⟩

lemma shift_avg (t : Fn n) (f : Fn n → ℝ) :
    (𝔼 z, f (plus z t)) = 𝔼 z, f z :=
  Fintype.expect_equiv (shift t) _ _ fun _ => rfl

def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma ind_of (p : Prop) (h : p) : ind p = 1 := by simp [ind, h]
@[simp] lemma ind_not (p : Prop) (h : ¬p) : ind p = 0 := by simp [ind, h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

def miss (A : Pool n) (f : Fn n) := ind (f ∉ A)
def event (A : Pool n) (f g h : Fn n) := ind (f ∈ A ∧ g ∈ A ∧ h ∉ A)
def lost (A : Pool n) (t z : Fn n) := ind (z ∈ A ∧ plus z t ∉ A)
def kept (A : Pool n) (t z : Fn n) := ind (z ∈ A ∧ plus z t ∈ A)
def density (A : Pool n) := 𝔼 z, ind (z ∈ A)
def gap (A : Pool n) (t : Fn n) := 𝔼 z, lost A t z

lemma gap_nonneg (A : Pool n) (t : Fn n) : 0 ≤ gap A t :=
  expect_nonneg fun _ _ => ind_nonneg _

lemma kept_mean (A : Pool n) (t : Fn n) : 𝔼 z, kept A t z = density A - gap A t := by
  rw [density, gap, ← expect_sub_distrib]
  apply expect_congr rfl
  intro z _
  by_cases h : z ∈ A <;> by_cases h' : plus z t ∈ A <;> simp [kept, lost, ind, h, h']

lemma gap_le (A : Pool n) (t : Fn n) :
    gap A t ≤ miss A t + 𝔼 z, event A z t (plus z t) := by
  rw [gap, ← Fintype.expect_const (ι := Fn n) (miss A t), ← expect_add_distrib]
  apply expect_le_expect
  intro z _
  by_cases h : t ∈ A
  · by_cases hz : z ∈ A <;> by_cases he : plus z t ∈ A <;>
      simp [lost, event, miss, ind, h, hz, he]
  · have h1 : lost A t z ≤ 1 := by unfold lost ind; split <;> norm_num
    simpa [event, miss, ind, h] using h1

theorem gap_subadd (A : Pool n) (t u : Fn n) :
    gap A (plus t u) ≤ gap A t + gap A u := by
  unfold gap
  rw [← shift_avg t (lost A u), ← expect_add_distrib]
  apply expect_le_expect
  intro z _
  by_cases hz : z ∈ A <;> by_cases ht : plus z t ∈ A <;>
    by_cases hu : plus z (plus t u) ∈ A <;>
      norm_num [lost, ind, plus_assoc, ht, hz, hu]

theorem gap_mean (A : Pool n) :
    𝔼 t, gap A t = density A * (1 - density A) := by
  have hs (z : Fn n) : 𝔼 t, lost A t z = ind (z ∈ A) * (1 - density A) := by
    by_cases hz : z ∈ A
    · rw [ind_of _ hz, one_mul, density, ← shift_avg z (fun t => ind (t ∈ A)),
        ← Fintype.expect_const (ι := Fn n) (1:ℝ), ← expect_sub_distrib]
      apply expect_congr rfl
      intro t _
      by_cases h : plus t z ∈ A <;> simp [lost, ind, plus_comm z t, h, hz]
    · simp [lost, ind, hz]
  unfold gap
  rw [expect_comm]
  simp_rw [hs]
  rw [← expect_mul, density]

def contribution (A : Pool n) (g h : Fn n) : ℝ :=
  if g ∈ A ∧ h ∈ A then gap A (meet g h) else 0

def productGap (A : Pool n) : ℝ := 𝔼 g, 𝔼 h, contribution A g h

lemma contribution_nonneg (A : Pool n) (g h : Fn n) : 0 ≤ contribution A g h := by
  unfold contribution
  split
  · exact gap_nonneg _ _
  · exact le_rfl

lemma productGap_nonneg (A : Pool n) : 0 ≤ productGap A :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => contribution_nonneg _ _ _

lemma four_bound (A : Pool n) (t u g h : Fn n) :
    kept A t g * kept A u h * gap A (meet t u) ≤
    contribution A g h + contribution A (plus g t) h +
      (contribution A g (plus h u) + contribution A (plus g t) (plus h u)) := by
  by_cases he : (g ∈ A ∧ plus g t ∈ A) ∧ (h ∈ A ∧ plus h u ∈ A)
  · obtain ⟨⟨hg, hgt⟩,hh,hhu⟩ := he
    simp only [kept, ind_of _ (And.intro hg hgt), ind_of _ (And.intro hh hhu), one_mul,
      contribution, ite_eq_left (And.intro hg hh), ite_eq_left (And.intro hgt hh),
      ite_eq_left (And.intro hg hhu), ite_eq_left (And.intro hgt hhu)]
    rw [four_products g h t u]
    exact (gap_subadd _ _ _).trans (add_le_add (gap_subadd _ _ _) (gap_subadd _ _ _))
  · have hz : kept A t g * kept A u h = 0 := by
      by_cases hl : g ∈ A ∧ plus g t ∈ A
      · rw [kept, kept, ind_not _ (fun hr => he ⟨hl, hr⟩), mul_zero]
      · rw [kept, ind_not _ hl, zero_mul]
    rw [hz, zero_mul]
    exact add_nonneg
      (add_nonneg (contribution_nonneg _ _ _) (contribution_nonneg _ _ _))
      (add_nonneg (contribution_nonneg _ _ _) (contribution_nonneg _ _ _))

theorem product_bound (A : Pool n) (t u : Fn n) :
    (density A - gap A t) * (density A - gap A u) * gap A (meet t u) ≤
      4 * productGap A := by
  have h := expect_le_expect (s := univ) fun g _ =>
    expect_le_expect (s := univ) fun j _ => four_bound A t u g j
  have hs (g : Fn n) : 𝔼 j, contribution A g (plus j u) = 𝔼 j, contribution A g j :=
    shift_avg u (contribution A g)
  have hs' : (𝔼 g, 𝔼 j, contribution A (plus g t) j) = productGap A :=
    shift_avg t (fun g => 𝔼 j, contribution A g j)
  simp only [expect_add_distrib, hs, hs', ← expect_mul, ← mul_expect, kept_mean] at h
  unfold productGap at *
  linarith only [h]

end QGCT.Coverage
