module

public import QGCT.Masking.QueryAnchorPairs

/-!
# One auxiliary row recovers signed moments at every odd-return place

The original signed probe is extended by a single row with phase +1.
Only the first nonconstant coefficient of each local denominator is
used. At every order at least two this data recovers all the signed
translated moments, even when the number of return cycles is even.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open FiniteField PowerSeries
open scoped Classical PowerSeries.WithPiTopology

namespace Coherent.Witness

variable {n d t : ℕ} {f g : BooleanFunction n} {S : Finset (BitString n)}

def paddedProbe (f : BooleanFunction n) (S : Finset (BitString n)) : Option (BitString n) → Bool
  | none => false
  | some x => parityProbe (translates f) S x

theorem padded_count (f : BooleanFunction n) (S : Finset (BitString n)) :
    Phase.count (paddedProbe f S) = mass f S := by
  rw [mass,Phase.count,Phase.count,Quantum.accepting,Quantum.accepting,card_filter,card_filter,
    Fintype.sum_option]
  simp only [paddedProbe,Bool.false_eq_true,ite_false,zero_add]
  apply sum_congr rfl
  intro i _
  congr 1

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (P : Place K)

def anchored (n d : ℕ) (f : BooleanFunction n) (S : Recovery.Tests n d) :=
  probeFactor h s (paddedProbe f S.val) P

def first (n d : ℕ) (f : BooleanFunction n) (S : Recovery.Tests n d) :=
  coeff (degree P) (anchored h s P n d f S)

theorem first_iff :
    first h s P n d f = first h s P n d g ↔ anchored h s P n d f = anchored h s P n d g := by
  simp only [funext_iff,first,anchored,probeFactor_eq_iff_coeff]

theorem first_signed (hp : Odd (degree P / Nat.gcd H.index (degree P))) (hd : 2 ≤ d)
    (he : first h s P n d f = first h s P n d g) :
    Recovery.distinct n d f = Recovery.distinct n d g := by
  apply recover_moments hd
  intro S hS
  have hu := congrFun ((first_iff h s P).mp he) ⟨S,hS⟩
  rw [anchored,anchored,probeFactor_eq_iff,padded_count,padded_count,
    Fintype.card_option,Moments.rows] at hu
  exact (hu.resolve_left (Nat.not_even_iff_odd.mpr hp)).imp_right And.right

theorem signed_iff {u v : BooleanFunction n} :
    Recovery.distinct n d u = Recovery.distinct n d v ↔ Agreement u v d := by
  rw [agreement_iff_markedMatch,← walshAgreement_iff_markedMatch]
  constructor
  · intro he S hS
    rw [translates_walsh,translates_walsh]
    exact congrArg Complex.ofReal (congrFun he ⟨S,hS⟩)
  intro he
  funext S
  have hh := he S.val S.property
  rw [translates_walsh,translates_walsh] at hh
  exact Complex.ofReal_injective hh

theorem first_agreement (hp : Odd (degree P / Nat.gcd H.index (degree P))) (hd : 2 ≤ d) :
    first h s P n d f = first h s P n d g ↔ Agreement f g d := by
  refine ⟨fun he => signed_iff.mp (first_signed h s P hp hd he),fun ha => ?_⟩
  rw [first_iff]
  funext S
  rw [anchored,anchored,probeFactor_eq_iff,padded_count,padded_count]
  right
  left
  have hh := (walshAgreement_iff_markedMatch _ _ _).mpr
    ((agreement_iff_markedMatch _ _ _).mp ha) S.val S.property
  rw [mass_trace,mass_trace,sub_right_inj,mul_right_inj' (by norm_num : (2:ℂ) ≠ 0)] at hh
  exact Nat.cast_injective hh

def decode (n d : ℕ) : (Recovery.Tests n d → ℂ) → Recovery.Tests n d → ℝ :=
  Function.extend (first h s P n d) (Recovery.distinct n d) (fun _ _ => 0)

theorem decode_first (hp : Odd (degree P / Nat.gcd H.index (degree P))) (hd : 2 ≤ d) :
    decode h s P n d ∘ first h s P n d = Recovery.distinct n d := by
  have he : Function.FactorsThrough (Recovery.distinct n d) (first h s P n d) :=
    fun _ _ => first_signed h s P hp hd
  exact funext (he.extend_apply (fun _ _ => 0))

theorem anchored_criterion {X : Type*} [PseudoMetricSpace X] {a b : X}
    (hab : 0 < dist a b) (hp : Odd (degree P / Nat.gcd H.index (degree P)))
    (ht : 0 < t) (F : Finset (BooleanFunction n)) (x : BooleanFunction n) :
    Possible (cloud F) x t ↔
      Exposed (t := t) a b (decode h s P n (2*t) ∘ first h s P n (2*t)) F x := by
  rw [decode_first _ _ _ hp (by omega),network_criterion hab]

theorem anchored_knows_iff (n : ℕ) (ht : 0 < t) :
    Knows n t (anchored h s P n (2*t)) ↔ Odd (degree P / Nat.gcd H.index (degree P)) := by
  constructor
  · intro hk
    by_contra hn
    have he : anchored h s P n (2*t) (zeroTable n) = anchored h s P n (2*t) (oneTable n) :=
      funext fun _ => (probeFactor_eq_iff ..).mpr (Or.inl (Nat.not_odd_iff_even.mp hn))
    exact zero_impossible n t ((hk {zeroTable n} _ _ he).mpr (one_possible n ht))
  intro hp F u v he
  exact possible_of_equal F (first_signed h s P hp (by omega : 2 ≤ 2*t) ((first_iff ..).mpr he))

end Coherent.Witness

end QGCT.Masking
