module

public import QGCT.Cycles.SatAnchorProbe
public import QGCT.Langlands.ArithmeticOmission

/-!
# An exact arithmetic transfer on raw SAT coordinates

Taking all controls gives the signed moment of the accepting rows of the
embedded verifier, scaled by twice the control multiplicity. Omitting even
one control annihilates the difference, with any payload and witness twist.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

open QGCT.Langlands.Arithmetic
variable {m : ℕ}

def moment (B : Description) (S T : Finset (Fin m)) : ℂ :=
  ∑ u ∈ positives B m, walsh u.1 S * walsh u.2 T

def difference (B : Description) (S : Finset (Coordinates n n)) :=
  walshMoment (label (rows sat n)) univ S - walshMoment (label (rows (compare B) n)) univ S

theorem event_sum (B : Description) (S : Finset (Coordinates n n)) :
    difference B S = ∑ u ∈ events B n, (walsh (label (rows sat n) u) S -
      walsh (label (rows (compare B) n) u) S) := by
  rw [difference,walshMoment,walshMoment,← sum_sub_distrib,events,sum_filter]
  apply sum_congr rfl
  intro u _
  split
  · rfl
  next he =>
    have hs : rows sat n u.1 u.2 = rows (compare B) n u.1 u.2 := by
      rw [rows,rows,compare_check,Bool.eq_false_iff.mpr he,Bool.xor_false]
    have hl : label (rows sat n) u = label (rows (compare B) n) u := by
      funext a
      cases a
      · exact hs
      next b => cases b <;> rfl
    rw [hl,sub_self]

theorem signal (B : Description) (R S T : Finset (Fin m)) :
    difference B (probe R S T) =
      if R = univ then (2:ℂ)^(m+1) * moment B S T else 0 := by
  rw [event_sum,events_image,sum_image encoded_injective.injOn,sum_product]
  calc
    _ = ∑ z : BitString m, 2 * (walsh z univ * walsh z R) * moment B S T := by
      apply sum_congr rfl
      intro z _
      rw [moment,mul_sum]
      apply sum_congr rfl
      intro u hu
      exact probe_change B (z,u) hu R S T
    _ = _ := by
      rw [← sum_mul,← mul_sum,walsh_dual,Fintype.card_fin]
      split
      · next h =>
        rw [ite_eq_left h.symm,pow_succ']
      next h =>
        rw [ite_eq_right (Ne.symm h),mul_zero,zero_mul]

theorem at_controls (B : Description) (S T : Finset (Fin m)) :
    difference B (probe univ S T) = (2:ℂ)^(m+1) * moment B S T := by
  rw [signal,ite_eq_left rfl]

theorem total_moment (B : Description) (m : ℕ) :
    moment B (∅ : Finset (Fin m)) ∅ = (positives B m).card := by
  simp [moment,walsh]

theorem at_threshold (B : Description) (m : ℕ) :
    difference B (probe (univ : Finset (Fin m)) ∅ ∅) =
      (2:ℂ)^(m+1) * (positives B m).card := by
  rw [at_controls,total_moment]

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


def gap (B : Description) (R S T : Finset (Fin m)) :=
  coeff 1 (wireL h s (label (rows sat (width m))) (probe R S T)) -
    coeff 1 (wireL h t (label (rows (compare B) (width m))) (probe R S T))

theorem gap_exact (B : Description) (R S T : Finset (Fin m)) :
    gap h s t B R S T = if R = univ then
      (Nat.card k : ℂ) * ((2:ℂ)^(m+1) * moment B S T) else 0 := by
  rw [gap,coeff_one_wireL,coeff_one_wireL,← mul_sub,← difference,signal]
  split <;> simp

theorem gap_total (B : Description) (m : ℕ) :
    gap h s t B (univ : Finset (Fin m)) ∅ ∅ =
      (Nat.card k : ℂ) * ((2:ℂ)^(m+1) * (positives B m).card) := by
  rw [gap_exact,ite_eq_left rfl,total_moment]

end Anchor

end PrefixGeometry

end QGCT.Cycles
