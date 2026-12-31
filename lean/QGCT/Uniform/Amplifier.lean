module

public import QGCT.Uniform.Weights
import Mathlib.Data.Set.Finite.List

/-!
# Amplification by a marked outcome

An extra basis state makes the denominator total. Multiplicity 2^|x|
on each accepting witness makes the normalized non-marker measurement
converge to the language indicator uniformly away from finitely many
words. Even a single accepting witness suffices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Filter

namespace QGCT

namespace Description

def multiplicity (D : Description) (x : List Bool) := Phase.count (D.test x)

theorem sharp (D : Description) : D.multiplicity ∈ SharpP encBits :=
  ⟨D.length,D.check,D.efficient,fun _ => rfl⟩

def signal (D : Description) := Uniform.Ratio.amplified D.multiplicity D.sharp

variable (D : Description)

theorem signal_value (x : List Bool) :
    D.signal.reading.value x =
      (2^x.length * D.multiplicity x:ℕ) / ((2^x.length * D.multiplicity x:ℕ)+1:ℝ) := by
  change _ / (↑(2 ^ x.length * D.multiplicity x + 1:ℕ) : ℝ) = _
  rw [Nat.cast_add,Nat.cast_one]
  rfl

theorem rejected {x : List Bool} (h : x ∉ D.language) :
    D.signal.reading.value x = 0 := by
  have hz : D.multiplicity x = 0 := Nat.eq_zero_of_not_pos (mt (D.mem_iff_count x).mpr h)
  simp [D.signal_value,hz]

theorem accepted {x : List Bool} (h : x ∈ D.language) :
    1 - 1/((x.length:ℝ)+1) ≤ D.signal.reading.value x := by
  have hp : 0 < D.multiplicity x := (D.mem_iff_count x).mp h
  have ht : x.length ≤ 2^x.length * D.multiplicity x :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hp)
  have hc : (x.length:ℝ) ≤ (2^x.length * D.multiplicity x:ℕ) := by exact_mod_cast ht
  rw [D.signal_value]
  field_simp
  linarith

open QGCT.Uniform in
theorem unit_signal (e : Pairs) (ho : ∃ᶠ j in atTop, oriented e D.language j) :
    essential (D.signal.reading.commutator e) = 1 := by
  refine le_antisymm ((essential_le_norm _).trans (Reading.commutator_norm _ _))
    (le_of_not_gt fun h => ?_)
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr')
  have ht := (port_infinity e false).eventually (List.finite_length_le Bool n).compl_mem_cofinite
  obtain ⟨j,⟨hx,hy⟩,hj,he⟩ := (ho.and_eventually
    (ht.and (D.signal.reading.pairs_of_essential_lt e hr))).exists
  have hl : n < (e (j,false)).length := lt_of_not_ge hj
  have hc : 1/(((e (j,false)).length : ℝ)+1) ≤ 1/((n:ℝ)+1) := by gcongr
  rw [D.rejected hy] at he
  linarith only [hc,hn,(abs_lt.mp he).2,D.accepted hx]

end Description

namespace Uniform

theorem Universal.unit_signal (U : Universal) {D : Description} (h : D.language ∉ P encBits) :
    essential (D.signal.reading.commutator U.pair) = 1 :=
  D.unit_signal U.pair (U.loud _ (Universal.decidable_np D.in_NP) h).often

theorem Quiet.signal_witness {D : Description} (h : D.language ∉ P encBits) :
    ∃ S : Quiet, essential (D.signal.reading.commutator S.pair) = 1 := by
  obtain ⟨S,hs⟩ := (Quiet.criterion (Universal.decidable_np D.in_NP)).mp h
  exact ⟨S,D.unit_signal S.pair (Eventually.of_forall hs).frequently⟩

theorem ratio_dichotomy (U : Universal) :
    (P encBits = NP encBits ∧ ∀ R : Ratio, R.reading.radius = 0 ∧
      IsCompactOperator (R.reading.commutator U.pair) ∧
      ∀ S : Quiet, IsCompactOperator (R.reading.commutator S.pair)) ∨
    (P encBits ≠ NP encBits ∧ ∃ (D : Description) (S : Quiet),
      D.signal.reading.radius = 1/2 ∧
      essential (D.signal.reading.commutator U.pair) = 1 ∧
      essential (D.signal.reading.commutator S.pair) = 1) := by
  by_cases h : P encBits = NP encBits
  · exact Or.inl ⟨h,fun R => ⟨R.radius_zero h,(compact_iff _).mpr (R.vanishing h U),R.quiet h⟩⟩
  obtain ⟨D,hd⟩ := U.separation_iff.mp h
  have hp := (U.split_iff (Universal.decidable_np D.in_NP)).mpr hd
  obtain ⟨S,hs⟩ := Quiet.signal_witness hp
  have hu := U.unit_signal hp
  refine Or.inr ⟨h,D,S,?_,hu,hs⟩
  linarith only [D.signal.reading.metric_identity U D.signal.cuts,hu]

end Uniform
end QGCT
