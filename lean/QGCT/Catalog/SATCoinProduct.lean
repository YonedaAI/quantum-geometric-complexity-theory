module

public import QGCT.Catalog.SATCoinCredit

/-!
# A lower bound with average error over both SAT inputs and random paths

The machine may flip a fair coin at every transition. Its movement is
charged in expectation under the same law as the error, while space
controls the width of every valid crossing record.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {P : MultiTapePTM k Bool Q} {q j a : ℕ}

def volume (d T : ℕ) : ℝ := population d * 2^T

theorem volume_pos (d T : ℕ) : 0 < volume d T :=
  mul_pos (population_pos _) (by positivity)

def surplus (P : MultiTapePTM k Bool Q) (d p q T : ℕ) :=
  ∑ z : Point d, ∑ u : BitString T, credit P p q z u

def expense (P : MultiTapePTM k Bool Q) (p q S : ℕ) (z : Point d) (u : BitString T) :=
  costBits k Q T S * moves P (start P p q z) (List.ofFn u)

def spent (P : MultiTapePTM k Bool Q) (d p q T S : ℕ) :=
  ∑ z : Point d, ∑ u : BitString T, (expense P p q S z u : ℝ)

theorem spend (P : MultiTapePTM k Bool Q) (p q S : ℕ) (z : Point d) (u : BitString T) :
    (∑ r : Mark p q, charge P S r z u) ≤ expense P p q S z u := by
  unfold charge expense transcript
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (sum_scan (Parity.cut_inj d) P _ _)

theorem all_constant (d T : ℕ) (x : ℝ) :
    ∑ _z : Point d, ∑ _u : BitString T, x = volume d T * x := by
  simp only [sum_const,card_univ,nsmul_eq_mul,BitString.card,volume,population]
  push_cast
  ring

theorem cap (P : MultiTapePTM k Bool Q) (d p q T S : ℕ) :
    spent P d p q T S ≤ volume d T * (↑(costBits k Q T S * T : ℕ) : ℝ) := by
  rw [← all_constant]
  refine sum_le_sum fun z _ => sum_le_sum fun u _ => Nat.cast_le.mpr ?_
  exact Nat.mul_le_mul_left _ ((moves_le P _ _).trans_eq List.length_ofFn)

variable [Finite Q] (H : Bounds P d p q T S)
include H

theorem Bounds.correlation (hj : 0 < j) (ha : j+2*a ≤ d) :
    (gapLength p q : ℝ)*j * (surplus P d p q T - volume d T/2^a) ≤
      spent P d p q T S := by
  have hs := sum_le_sum (s := univ) (fun r _ => H.ordinary r hj ha)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  simp only [← mul_sum,sum_sub_distrib] at hs
  rw [← mul_assoc,all_constant d T (1/2^a),mul_one_div] at hs
  conv at hs => rhs; rw [sum_comm]
  refine hs.trans (sum_le_sum fun z _ => ?_)
  rw [sum_comm]
  exact sum_le_sum fun u _ => by exact_mod_cast spend P p q S z u

theorem Bounds.average (hd : 16 ≤ d) (hg : volume d T ≤ 3*surplus P d p q T) :
    (gapLength p q : ℝ) * d * volume d T ≤ 8 * spent P d p q T S := by
  have hu := H.correlation (show 0 < d-6 by omega) (show d-6+2*3 ≤ d by omega)
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have ht : (↑(d-6) : ℝ) = (d:ℝ)-6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hz := volume_pos d T
  have hf : (d : ℝ)*volume d T ≤
      8*(↑(d-6) : ℝ)*(surplus P d p q T - volume d T/2^3) := by
    rw [ht]
    nlinarith [mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ (d:ℝ)-6 by linarith)]
  nlinarith only [hu,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (gapLength p q))]

theorem Bounds.product (hd : 16 ≤ d) (hg : volume d T ≤ 3*surplus P d p q T) :
    gapLength p q * d ≤ 8 * (costBits k Q T S*T) := by
  have hu := H.average hd hg
  have hv := cap P d p q T S
  have he : (gapLength p q : ℝ)*d ≤ 8*(↑(costBits k Q T S * T : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_right _ (volume_pos d T)
    nlinarith only [hu,hv]
  exact_mod_cast he


end Coins

end QGCT.Catalog.Split
