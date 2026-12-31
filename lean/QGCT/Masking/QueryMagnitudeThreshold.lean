module

public import QGCT.Masking.QueryMagnitudeSchedules

/-!
# The exact threshold for preserving polynomial resources under sign loss

A measurement may retain any information between signed equality
and equality of magnitudes at the scheduled orders. For every such
measurement the gate and maximum-price thresholds coincide, even
for arbitrary changes of the schedule with input width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter Asymptotics
open scoped Classical

namespace Coherent.Magnitude

abbrev Tests := (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop

abbrev Resource := {n : ℕ} → BooleanFunction n → ℕ

def Preserves (T : Tests) (R : Resource) : Prop :=
  ∀ f g : Tables, (∀ᶠ n in atTop, T n (f n) (g n)) →
    (PolynomiallyBounded (fun n => R (f n)) ↔ PolynomiallyBounded (fun n => R (g n)))

structure Measures (U : ℕ → Set ℕ) (T : Tests) : Prop where
  signed : ∀ n f g, Signed (U n) f g → T n f g
  unsigned : ∀ n f g, T n f g → Unsigned (U n) f g

def depth (U : ℕ → Set ℕ) (n : ℕ) := extent (U n) n

def Enough (U : ℕ → Set ℕ) :=
  (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (depth U n:ℝ))

variable {U : ℕ → Set ℕ} {T : Tests}

theorem hidden_le (n t : ℕ) :
    2^(n/(t+1)) ≤ (2^((n-1)/(2*t+1)))^2 * 4 := by
  rw [← pow_mul,show 4 = 2^2 by rfl,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
  apply (Nat.div_mul_le_self ..).trans
  let m := (n-1)/(2*t+1)
  have hh : n-1 < (2*t+1)*(m+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  change n ≤ (m*2+2)*(t+1)
  linarith only [hh,show n ≤ (n-1)+1 by omega,Nat.zero_le m]

theorem Measures.necessary (h : Measures U T)
    (hp : Preserves T size ∨ Preserves T batchSize) : Enough U := by
  choose f g he hg hf using fun n => witness (U n) n
  have hv : ∀ᶠ n in atTop, T n (f n) (g n) :=
    Eventually.of_forall fun n => h.signed _ _ _ (he n)
  have hl : PolynomiallyBounded (fun n => size (g n)) := by
    have := easyBudget_poly
    exact (show PolynomiallyBounded (fun n => easyBudget n + 4) by fun_prop).mono_of_le hg
  have hh : PolynomiallyBounded (fun n => batchSize (f n)) := by
    rcases hp with hs|hs
    · exact batch_poly_of_size ((hs f g hv).mpr hl)
    exact (hs f g hv).mpr (batch_poly_of_size hl)
  have hw : PolynomiallyBounded (fun n => 2^((n-1)/(2*depth U n+1))) :=
    (classExponent_poly hh).mono_of_le hf
  apply (scale_iff_bigO (depth U)).mp
  exact (show PolynomiallyBounded (fun n => (2^((n-1)/(2*depth U n+1)))^2 * 4)
    by fun_prop).mono_of_le fun n => hidden_le n _

theorem Measures.classifies (h : Measures U T) :
    (Preserves T size ↔ Enough U) ∧ (Preserves T batchSize ↔ Enough U) := by
  have hi (he : Enough U) : Preserves T size ∧ Preserves T batchSize := by
    have hr := (scale_iff_bigO (depth U)).mpr he
    exact ⟨fun f g hh => (transfer hr (x := f) (y := g)
      (hh.mono fun n hn => (h.unsigned n _ _ hn).at_extent)).1,
      fun f g hh => (transfer hr (x := f) (y := g)
        (hh.mono fun n hn => (h.unsigned n _ _ hn).at_extent)).2⟩
  exact ⟨⟨fun hs => h.necessary (.inl hs),fun he => (hi he).1⟩,
    ⟨fun hs => h.necessary (.inr hs),fun he => (hi he).2⟩⟩

theorem absolute (U : ℕ → Set ℕ) :
    (Preserves (fun n f g => Unsigned (U n) f g) size ↔ Enough U) ∧
    (Preserves (fun n f g => Unsigned (U n) f g) batchSize ↔ Enough U) :=
  Measures.classifies ⟨fun _ _ _ h d hd xs => congrArg abs (h d hd xs),fun _ _ _ h => h⟩

end Coherent.Magnitude

end QGCT.Masking
