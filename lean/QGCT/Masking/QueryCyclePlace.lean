module

public import QGCT.Masking.QueryCyclePrecision

/-!
# Finite-place coefficients at nonzero error

Read the same coefficient for each distinct parity subset. Divide
by the dimension of the c-fold tensor, and allow entrywise error
b⁻ⁿ. The representation uses any two choices of coset sections.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField Filter Asymptotics
open scoped Classical

namespace Coherent.Cycles

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (P : Place K) (D : ℕ → ℕ)

def measured (b : ℝ) : Magnitude.Tests := fun n f g =>
  ∀ S, |Recovery.localData h s P n (D n) f S - Recovery.localData h t P n (D n) g S| /
    (2^n)^(Nat.gcd H.index (degree P)) ≤ 1/b^n

theorem measured_eq {b : ℝ} (hb : 0 < b) :
    measured h s t P D b = Normalized
      (Magnitude.interval D (fun _ => Magnitude.active H P)) (Nat.gcd H.index (degree P)) b := by
  funext n f g
  apply propext
  constructor
  · intro he d hd xs
    obtain ⟨S,hS⟩ := Recovery.through_distinct (n := n) (ℓ := D n)
      ⟨⟨d,Nat.lt_succ_of_le hd.1⟩,xs⟩
    have hv := he S
    rw [Recovery.localData_eq h s hd.2,Recovery.localData_eq h t hd.2] at hv
    have hi (u : BooleanFunction n) : moment u xs = Recovery.distinct n (D n) u S := hS u
    rwa [hi,hi]
  intro he S
  by_cases ho : Magnitude.active H P
  · rw [Recovery.localData_eq h s ho,Recovery.localData_eq h t ho]
    exact he _ ⟨S.property,ho⟩ (Recovery.labels S.val)
  have hh := (probeFactor_eq_iff h s t (parityProbe (translates f) S.val)
    (parityProbe (translates g) S.val) P).mpr (Or.inl (Nat.not_odd_iff_even.mp ho))
  rw [Recovery.localData,Recovery.localData,hh,sub_self,abs_zero,zero_div]
  positivity

theorem place {b : ℝ} (hb : 0 < b) (hd : PolynomiallyBounded D)
    (he : Odd (Nat.gcd H.index (degree P)) ∨ b^2 ≠ 2^(Nat.gcd H.index (degree P)+1)) :
    let ok := Odd (degree P / Nat.gcd H.index (degree P)) ∧
      (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (D n:ℝ)) ∧
      2^(Nat.gcd H.index (degree P)+1) ≤ b^2
    (Magnitude.Preserves (measured h s t P D b) size ↔ ok) ∧
    (Magnitude.Preserves (measured h s t P D b) batchSize ↔ ok) := by
  have hu : Envelope (Magnitude.interval D (fun _ => Magnitude.active H P)) :=
    ⟨D,hd,Eventually.of_forall fun _ _ hm => hm.1⟩
  rw [measured_eq h s t P D hb]
  simpa only [Magnitude.interval_iff,Magnitude.active,Filter.eventually_const,and_assoc] using
    precision (Nat.gcd_pos_of_pos_right H.index (degree_pos P)) hb hu he

end Coherent.Cycles

end QGCT.Masking
