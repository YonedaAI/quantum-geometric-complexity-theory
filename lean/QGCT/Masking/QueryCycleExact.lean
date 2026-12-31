module

public import QGCT.Masking.QueryCycleJoint

/-!
# Exact equivalence across coherent, adaptive and local tests

A fixed return place with odd return exponent observes precisely the
joint law of all parities of the associated XOR row. Equality through
twice the query count is equivalent to equality of averaged acceptance
for every coherent experiment of that query count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Cycles

variable {n t d c : ℕ} {f g : BooleanFunction n} {A : Experiment n t → Prop} {ε : ℝ}

def HasParity (A : Experiment n t → Prop) :=
  ∀ s : Plan n, AcceptanceBudget (parityTest s t) 1 → A (parityTest s t)

def Outcomes (A : Experiment n t → Prop) (f g : BooleanFunction n) (c : ℕ) (ε : ℝ) :=
  ∀ E, A E → |observed E f c - observed E g c| / (2^n)^c ≤ ε

theorem Outcomes.close (h : Outcomes A f g c ε) (ha : HasParity A) (hd : d ≤ 2*t) :
    Close f g c d (2*(ε*(2^n)^c)) := by
  intro xs
  obtain ⟨s,hs,he⟩ := witness_plan hd xs
  have hh := (div_le_iff₀ (by positivity)).mp (h _ (ha _ hs))
  have hu : moment f xs ^ c - moment g xs ^ c =
      2 * (observed (parityTest s t) f c - observed (parityTest s t) g c) := by
    rw [mul_sub,he,he]
    ring
  rw [hu,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem observed_eq (E : Experiment n t)
    (h : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n, moment f xs ^ c = moment g xs ^ c) :
    observed E f c = observed E g c := by
  obtain ⟨a,ha⟩ := exists_budget E
  have hh := ha.control (f := f) (g := g) (c := c) (le_refl 0)
    (fun d hd xs => by rw [h d hd xs,sub_self,abs_zero])
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

theorem exact_iff (ha : HasParity A) :
    Outcomes A f g c 0 ↔ ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n,
      moment f xs ^ c = moment g xs ^ c := by
  constructor
  · intro h d hd xs
    have hh := h.close ha hd xs
    rwa [zero_mul,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  intro h E _
  rw [observed_eq E h,sub_self,abs_zero,zero_div]

theorem coherent_iff (f g : BooleanFunction n) (c t : ℕ) :
    (∀ E : Experiment n t, observed E f c = observed E g c) ↔ Adaptive f g c (2*t) 0 := by
  rw [adaptive_iff,← exact_iff (A := fun _ => True) (fun _ _ => trivial)]
  simp only [Outcomes,true_implies,div_le_iff₀ (by positivity :
    (0:ℝ) < (2^n)^c),zero_mul,abs_nonpos_iff,sub_eq_zero]

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

theorem at_place {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {P : Place K} (hP : Magnitude.active H P)
    (f g : BooleanFunction n) (t : ℕ) :
    (∀ E : Experiment n t, observed E f (Nat.gcd H.index (degree P)) =
      observed E g (Nat.gcd H.index (degree P))) ↔
    ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n, probeFactor h s (Magnitude.tuple f xs) P =
      probeFactor h u (Magnitude.tuple g xs) P := by
  rw [coherent_iff,adaptive_iff]
  simp only [Magnitude.reads,iff_true_intro hP,true_implies]

end Coherent.Cycles

end QGCT.Masking
