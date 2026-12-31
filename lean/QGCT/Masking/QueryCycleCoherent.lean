module

public import QGCT.Masking.QueryCycleExact

/-!
# Quantitative transfer for coherent measurements with bounded expansion

A measurement family may depend on the number of XOR factors and
the query count. Only the nonresolving powers require a growth
hypothesis on the acceptance expansions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Mixed

open Cycles (HasParity AcceptanceBudget Outcomes)

abbrev Families := (n t c : ℕ) → Experiment n t → Prop

def doubled (U : Schedule) : Schedule := fun n d => {c | ∃ t, d ≤ 2*t ∧ c ∈ U n t}

def coherent (U : Schedule) (A : Families) (b : ℝ) : Magnitude.Tests := fun n f g =>
  ∀ t, ∀ c ∈ U n t, Outcomes (A n t c) f g c (1/b^n)

def Mild (U : Schedule) (b : ℝ) (A : Families) :=
  ∀ a : ℝ, 1 < a → ∀ᶠ n in atTop, ∀ t, ∀ c ∈ U n t,
    0 < c → b^2 < 2^(c+1) → ∀ E, A n t c E → AcceptanceBudget E (a^n)

def IncludesParity (U : Schedule) (A : Families) :=
  ∀ᶠ n in atTop, ∀ t, ∀ c ∈ U n t, HasParity (A n t c)

variable {U : Schedule} {b a : ℝ} {A : Families} {n c t : ℕ} {f g : BooleanFunction n}

theorem high_capped.doubled (hu : high_capped U b) : high_capped (Mixed.doubled U) b := by
  obtain ⟨D,hD,hd⟩ := hu
  refine ⟨fun n => 2*D n,by fun_prop,?_⟩
  filter_upwards [hd] with n hn
  rintro d c ⟨t,ht,hc⟩ hp hi
  exact ht.trans (Nat.mul_le_mul_left _ (hn t c hc hp hi))

theorem IncludesParity.sees (ha : IncludesParity U A) (b : ℝ) :
    Sees (doubled U) b (coherent U A b) := by
  filter_upwards [ha] with n hn
  rintro f g h d c ⟨t,ht,hc⟩
  have he : (2^c/b)^n = (1/b^n)*(2^n)^c := by
    rw [div_pow,← pow_mul,mul_comm c n,pow_mul,one_div,inv_mul_eq_div]
  rw [he]
  exact (h t c hc).close (hn t c hc) ht

theorem coherent_bound (hb : 0 < b) (ha : 0 < a)
    (h : Reads (doubled U) a n f g) (hc : c ∈ U n t)
    (E : Experiment n t) (he : AcceptanceBudget E ((a/b)^n)) :
    |Cycles.observed E f c - Cycles.observed E g c| / (2^n)^c ≤ 1/b^n := by
  rw [Cycles.normalize]
  have hh : (2^c/b)^n = (a/b)^n*(2^c/a)^n := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [hh]
  exact he.control (by positivity)
    (fun d hd xs => (Cycles.normalize ..).mp (h d c ⟨t,hd,hc⟩ xs))

theorem Mild.tolerates (ha : Mild U b A) (hb : 0 < b) :
    Tolerates (doubled U) b (coherent U A b) := by
  intro a hab
  filter_upwards [ha _ ((one_lt_div hb).mpr hab)] with n hn
  intro f g hs hr t c hc E he
  by_cases h : 0 < c ∧ b^2 < 2^(c+1)
  · exact coherent_bound hb (hb.trans hab) hr hc E (hn t c hc h.1 h.2 E he)
  have hh : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n, moment f xs ^ c = moment g xs ^ c := by
    intro d hd xs
    rcases Nat.eq_zero_or_pos c with rfl|hp
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (hs d ⟨c,⟨t,hd,hc⟩,hp,le_of_not_gt fun hi => h ⟨hp,hi⟩⟩ xs)
  rw [Cycles.observed_eq E hh,sub_self,abs_zero,zero_div]
  positivity

theorem coherent_tests (hb : 0 < b) (hu : high_capped U b)
    (hp : IncludesParity U A) (ha : Mild U b A) :
    Compatible (doubled U) b (coherent U A b) :=
  ⟨hp.sees b,ha.tolerates hb,hu.doubled⟩

def spectral (L : ℕ → ℝ) : Families := fun n _ _ E => AcceptanceBudget E (L n)

theorem spectral_tests (hb : 0 < b) (hu : high_capped U b)
    {L : ℕ → ℝ} (hl : ∀ᶠ n in atTop, 1 ≤ L n)
    (hL : ∀ a : ℝ, 1 < a → ∀ᶠ n in atTop, L n ≤ a^n) :
    Compatible (doubled U) b (coherent U (spectral L) b) := by
  apply coherent_tests hb hu
  · filter_upwards [hl] with n hn
    exact fun _ _ _ _ h => Cycles.Budget.weaken h hn
  intro a ha
  filter_upwards [hL a ha] with n hn
  exact fun _ _ _ _ _ _ h => Cycles.Budget.weaken h hn

end Coherent.Mixed

end QGCT.Masking
