module

public import QGCT.LinearRank.Sampling

/-!
# A local, quantitative Ingleton condition

For the linear ceiling it suffices to test each pair of Boolean functions
together with its AND and OR. All four variables may share an arbitrary
background pool. A positive slack in these tests is carried through the
proof and will yield a quantitative separation for submodular prices.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank.Rank

open scoped Classical BigOperators
open Finset

variable {α Ω Δ : Type*} {τ : ℝ}

/-- Positive values measure violations of Ingleton's inequality. -/
def gap (p : Rank α) (A B C D : Set α) :=
  p.info A B - (p.cmi A B C + p.cmi A B D + p.info C D)

def ApproxIngleton (p : Rank α) (τ : ℝ) : Prop := ∀ A B C D, p.gap A B C D ≤ τ

theorem gap_eq (p : Rank α) (A B C D : Set α) :
    p.gap A B C D =
      p.value A + p.value B + p.value (C ∪ D) +
        p.value ((A ∪ B) ∪ C) + p.value ((A ∪ B) ∪ D) -
      (p.value (A ∪ B) + p.value (A ∪ C) + p.value (A ∪ D) +
        p.value (B ∪ C) + p.value (B ∪ D)) := by
  unfold gap info cmi gain
  ring

theorem gap_contract (p : Rank α) (Z A B C D : Set α) :
    (p.contract Z).gap A B C D = p.gap (A ∪ Z) (B ∪ Z) (C ∪ Z) (D ∪ Z) := by
  have hz (Y : Set α) : Z ∪ (Z ∪ Y) = Z ∪ Y := by ext; simp
  simp only [gap_eq, contract_value, gain, Set.union_left_comm, Set.union_comm, hz]
  ring

theorem Ingleton.approx {p : Rank α} (i : p.Ingleton) : p.ApproxIngleton 0 :=
  fun A B C D => sub_nonpos.mpr (i A B C D)

def andOrGap (p : Rank (Table Ω)) (X Y : Table Ω) :=
  p.gap {meet X Y} {join X Y} {X} {Y}

/-- Only a two-function test, conditioned on a shared background. -/
def LocalIngleton (p : Rank (Table Ω)) (τ : ℝ) : Prop :=
  ∀ Z X Y, (p.contract Z).andOrGap X Y ≤ τ

theorem andOrGap_eq (p : Rank (Table Ω)) (Z : Tables Ω) (X Y : Table Ω) :
    (p.contract Z).andOrGap X Y =
      p.gap (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z) := by
  simp only [andOrGap, gap_contract, Set.singleton_union]

theorem ApproxIngleton.local_test {p : Rank (Table Ω)} (i : p.ApproxIngleton τ) :
    p.LocalIngleton τ := by
  intro Z X Y
  rw [andOrGap_eq]
  exact i _ _ _ _

theorem LocalIngleton.pull {p : Rank (Table Ω)} (i : p.LocalIngleton τ) (x : Ω → Δ) :
    (p.pull (fun f : Table Δ => f ∘ x)).LocalIngleton τ := by
  intro Z X Y
  simpa only [andOrGap, gap_eq, contract_value, gain, pull_value, Set.image_union,
    Set.image_singleton] using! i ((fun f : Table Δ => f ∘ x) '' Z) (X ∘ x) (Y ∘ x)

theorem sample_gap [Fintype Ω] [DecidableEq Ω] {p : Rank (Table Ω)}
    (i : ∀ X Y, p.andOrGap X Y ≤ τ) (X Y : Bit) : p.sample.andOrGap X Y ≤ τ := by
  have hs := Finset.expect_le_expect (s := univ) (fun (ω : Ω → Row) _ =>
    i (instanceAt ω X) (instanceAt ω Y))
  simpa only [andOrGap, gap_eq, sample_value, Set.image_union, Set.image_singleton,
    Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const] using! hs

end QGCT.LinearRank.Rank
