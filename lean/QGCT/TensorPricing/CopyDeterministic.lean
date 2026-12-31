module

public import QGCT.TensorPricing.Copy
public import Mathlib.Data.Fintype.Sets

/-!
# Deterministic two-site transformations

An arbitrary map on two basis labels defines a linear transformation.
At distinct sites it is universally price-nonincreasing exactly when each
output depends only on the corresponding local input.

For simultaneous sends, each site may retain any local function of its own
input or erase it by taking that function constant. The two transmitted
functions have exact contextual multiplier equal to the product of their
image sizes, irrespective of the retained functions.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

variable {K A B C D H J : Type*}

/-- Deterministic local output labels, viewed as a linear process on basis states. -/
def deterministicProcess (K : Type*) [Field K] [DecidableEq C] [DecidableEq D]
    (f : A → B → C) (g : A → B → D) : Matrix (C × A) (D × B) K :=
  Matrix.of fun i j => if i.1 = f i.2 j.2 ∧ j.1 = g i.2 j.2 then 1 else 0

/-- Both output labels ignore the other site's input. -/
def LocalOutputs (f : A → B → C) (g : A → B → D) : Prop :=
  (∀ a b b', f a b = f a b') ∧ (∀ a a' b, g a b = g a' b)

variable [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D]

omit [Fintype A] [Fintype C] in
/-- An actual deterministic entry yields a nonzero one-by-one minor. -/
theorem deterministic_rank_pos [Nonempty A] [Nonempty B] (f : A → B → C) (g : A → B → D) :
    0 < (deterministicProcess K f g).rank := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  let i := fun _ : Unit => (f a b, a)
  let j := fun _ : Unit => (g a b, b)
  have he : (deterministicProcess K f g).submatrix i j = (1 : Matrix Unit Unit K) := by
    ext x y
    simp [i, j, deterministicProcess]
  have h := (deterministicProcess K f g).rank_submatrix_le_of_finite_width i j
  rw [he, Matrix.rank_one, Fintype.card_unit] at h
  exact h

/-- Small process rank excludes every cross-site dependency. -/
theorem deterministic_rank_one_iff [Nonempty A] [Nonempty B]
    (f : A → B → C) (g : A → B → D) :
    (deterministicProcess K f g).rank = 1 ↔ LocalOutputs f g := by
  constructor
  · intro he
    let T := deterministicProcess K f g
    have hcarry : Carries T 1 := he ▸ carries_rank T
    obtain ⟨U, V, huv⟩ := hcarry
    have hone (a : A) (b : B) : T (f a b, a) (g a b, b) = 1 := by
      simp [T, deterministicProcess]
    have hcross (a a' : A) (b b' : B) :
        f a b = f a b' ∧ g a' b' = g a b' := by
      have hn : T (f a b, a) (g a' b', b') ≠ 0 := by
        have h₁ := hone a b
        have h₂ := hone a' b'
        simp only [huv, Matrix.mul_apply, Fintype.sum_unique] at h₁ h₂ ⊢
        exact mul_ne_zero (left_ne_zero_of_mul (h₁ ▸ one_ne_zero))
          (right_ne_zero_of_mul (h₂ ▸ one_ne_zero))
      by_contra hf
      exact hn (by simp [T, deterministicProcess, hf])
    exact ⟨fun a b b' => (hcross a a b b').1, fun a a' b => (hcross a' a b b).2⟩
  · rintro ⟨hf, hg⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    have hp := deterministic_rank_pos (K := K) f g
    have he : deterministicProcess K f g =
        vecMulVec (fun i => if i.1 = f i.2 b then 1 else 0)
          (fun j => if j.1 = g a j.2 then 1 else 0) := by
      ext i j
      simp only [deterministicProcess, Matrix.of_apply, vecMulVec_apply]
      rw [hf i.2 j.2 b, hg i.2 a j.2]
      split_ifs <;> simp_all
    exact le_antisymm (he ▸ Matrix.rank_vecMulVec_le _ _) hp

variable {E : Type*} [PseudoMetricSpace E]

/-- Universal nonincrease is tested on arbitrary auxiliary matrices. -/
theorem deterministic_nonincrease_iff [Nonempty A] [Nonempty B]
    (a b : E) (hab : 0 < dist a b) (f : A → B → C) (g : A → B → D) :
    (∀ p ∈ contextGains a b (deterministicProcess K f g), p ≤ 0) ↔ LocalOutputs f g := by
  have hm := greatest_context_gain a b (deterministicProcess K f g)
  rw [← deterministic_rank_one_iff (K := K)]
  constructor
  · intro h
    have hp := deterministic_rank_pos (K := K) f g
    by_contra hne
    have hgt : 0 < twoSitePrice a b (deterministicProcess K f g) :=
      mul_pos hab (bits_pos (by omega))
    exact hgt.not_ge (h _ hm.1)
  · intro he p hp
    exact (hm.2 hp).trans (by simp [twoSitePrice, he])


section Exchange

variable [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]

/-- Alice keeps `f a` and sends `h a`. Bob keeps `g b` and sends `k b`. -/
def exchangeProcess (K : Type*) [Field K] (f : A → C) (h : A → H)
    (k : B → J) (g : B → D) : Matrix ((C × J) × A) ((H × D) × B) K :=
  deterministicProcess K (fun a b => (f a, k b)) (fun a b => (h a, g b))

omit [Fintype C] [Fintype J] in
/-- Only the two actual image labels have to cross the cut. -/
theorem exchange_rank_le (f : A → C) (h : A → H) (k : B → J) (g : B → D) :
    (exchangeProcess K f h k g).rank ≤
      Fintype.card (Set.range h) * Fintype.card (Set.range k) := by
  let L : Matrix ((C × J) × A) (Set.range h × Set.range k) K :=
    Matrix.of fun i z => if z.1 = Set.rangeFactorization h i.2 ∧ i.1 = (f i.2, z.2.val)
      then 1 else 0
  let R : Matrix (Set.range h × Set.range k) ((H × D) × B) K :=
    Matrix.of fun z j => if z.2 = Set.rangeFactorization k j.2 ∧ j.1 = (z.1.val, g j.2)
      then 1 else 0
  have he : exchangeProcess K f h k g = L * R := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single
      (Set.rangeFactorization h i.2, Set.rangeFactorization k j.2)]
    · simp only [L, R, Matrix.of_apply, exchangeProcess, deterministicProcess, true_and,
        Set.subtypeVal_rangeFactorization, ite_mul, one_mul, zero_mul]
      by_cases hi : i.1 = (f i.2, k j.2) <;> simp [hi]
    · rintro ⟨x, y⟩ _ hn
      by_cases hx : x = Set.rangeFactorization h i.2
      · have hy : y ≠ Set.rangeFactorization k j.2 := fun hy => hn (Prod.ext hx hy)
        simp [R, hy]
      · simp [L, hx]
    · simp
  rw [he, ← Fintype.card_prod]
  exact rank_le_shared_index L R

omit [Fintype C] [Fintype J] in
/-- One preimage of each transmitted value gives an identity minor. -/
theorem exchange_rank_ge (f : A → C) (h : A → H) (k : B → J) (g : B → D) :
    Fintype.card (Set.range h) * Fintype.card (Set.range k) ≤
      (exchangeProcess K f h k g).rank := by
  choose a ha using (fun v : Set.range h => v.property)
  choose b hb using (fun v : Set.range k => v.property)
  let r := fun z : Set.range h × Set.range k => ((f (a z.1), z.2.val), a z.1)
  let c := fun z : Set.range h × Set.range k => ((z.1.val, g (b z.2)), b z.2)
  have he : (exchangeProcess K f h k g).submatrix r c = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, exchangeProcess, deterministicProcess, Matrix.of_apply,
      r, c, hb, ha, Prod.mk.injEq, true_and, and_true, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]
    · have hn : ¬ (i.2.val = j.2.val ∧ j.1.val = i.1.val) :=
        fun h => hij (Prod.ext (Subtype.ext h.2.symm) (Subtype.ext h.1))
      simp [hij, hn]
  have hle := (exchangeProcess K f h k g).rank_submatrix_le_of_finite_width r c
  rwa [he, Matrix.rank_one, Fintype.card_prod] at hle

omit [Fintype C] [Fintype J] in
theorem exchange_rank (f : A → C) (h : A → H) (k : B → J) (g : B → D) :
    (exchangeProcess K f h k g).rank =
      Fintype.card (Set.range h) * Fintype.card (Set.range k) :=
  le_antisymm (exchange_rank_le f h k g) (exchange_rank_ge f h k g)

theorem exchange_rankMultiplier_iff [Nonempty A] [Nonempty B]
    (f : A → C) (h : A → H) (k : B → J) (g : B → D) (d : ℕ) :
    RankMultiplier (exchangeProcess K f h k g) d ↔
      Fintype.card (Set.range h) * Fintype.card (Set.range k) ≤ d := by
  rw [rankMultiplier_iff, exchange_rank]

/-- Exact contextual cost. Arbitrary correlations in the input cannot
increase the sum of the two independent image charges. -/
theorem exchange_greatest_gain [Nonempty A] [Nonempty B] (a b : E)
    (f : A → C) (h : A → H) (k : B → J) (g : B → D) :
    IsGreatest (contextGains a b (exchangeProcess K f h k g))
      (dist a b * (bits (Fintype.card (Set.range h)) + bits (Fintype.card (Set.range k)))) := by
  have hh : 0 < Fintype.card (Set.range h) :=
    Fintype.card_pos_iff.mpr (Set.range_nonempty h).to_subtype
  have hk : 0 < Fintype.card (Set.range k) :=
    Fintype.card_pos_iff.mpr (Set.range_nonempty k).to_subtype
  have he := greatest_context_gain a b (exchangeProcess K f h k g)
  rwa [twoSitePrice, exchange_rank, bits_mul hh hk] at he

end Exchange

end QGCT.TensorPricing
