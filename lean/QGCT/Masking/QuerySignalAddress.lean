module

public import QGCT.Masking.QuerySignalPolicy
public import QGCT.Masking.QueryTaggedRows

/-!
# A coupling bound in terms of the reachable addresses of a policy
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

open Cycles (Policy row outcomes)

theorem discrepancy_nonnegative (S : Finset (BitString n)) (f g : BooleanFunction n)
    (u : BitString n) : 0 ≤ discrepancies S f g u :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem transcript_difference (P : Policy n d) (f g : BooleanFunction n)
    (a : Fin c → BitString n) :
    (∑ y, |(if outcomes f c (P.addr y) a = y then (1:ℝ) else 0) -
      (if outcomes g c (P.addr y) a = y then (1:ℝ) else 0)|) ≤
      2 * ∑ i, discrepancies (footprint P) f g (a i) := by
  by_cases he : ∀ i, ∀ x ∈ footprint P, translates f (a i) x = translates g (a i) x
  · have hh (y) : outcomes f c (P.addr y) a = outcomes g c (P.addr y) a := by
      funext j
      apply Tagged.sign_injective
      unfold outcomes
      rw [Cycles.row_sign,Cycles.row_sign]
      exact prod_congr rfl fun i _ => congrArg sign (he i _ (footprint_mem P y j))
    simp only [hh,sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => discrepancy_nonnegative ..)
  push Not at he
  obtain ⟨i,x,hx,hx'⟩ := he
  have hu : 1 ≤ discrepancies (footprint P) f g (a i) := by
    unfold discrepancies
    apply le_trans _ (single_le_sum (fun y (_ : y ∈ footprint P) =>
      show (0:ℝ) ≤ if translates f (a i) y = translates g (a i) y then 0 else 1 by
        split <;> norm_num) hx)
    simp [hx']
  have hv := hu.trans (single_le_sum (fun j _ => discrepancy_nonnegative (footprint P) f g (a j))
    (mem_univ i))
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2))
  have hh (p q : Prop) [Decidable p] [Decidable q] :
      |(if p then (1:ℝ) else 0) - (if q then 1 else 0)| ≤
        (if p then 1 else 0) + (if q then 1 else 0) := by split_ifs <;> norm_num
  apply (sum_le_sum (fun y _ => hh (outcomes f c (P.addr y) a = y)
    (outcomes g c (P.addr y) a = y))).trans
  rw [sum_add_distrib,transcript_mass,transcript_mass]; norm_num

theorem policy_edits (P : Policy n d) (f g : BooleanFunction n) (c : ℕ) :
    P.tv f g c ≤ c*(#(footprint P):ℝ)*Noise.edits f g/2^n := by
  rw [Policy.tv,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold Policy.count Cycles.hits
  simp only [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
    (by positivity : 0≤(2:ℝ)^n)).trans
  rw [sum_comm]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => transcript_difference P f g _)
    (by positivity : 0≤(2:ℝ)^n)).trans
  rw [← mul_sum,mul_assoc,sum_coordinate_cost,discrepancy_sum]
  exact le_of_eq (by ring)

theorem fixed_edits (f g : BooleanFunction n) (c d : ℕ) :
    Cycles.Fixed f g c d (c*(d:ℝ)*Noise.edits f g/2^n) := by
  intro e he xs
  apply (policy_edits _ _ _ _).trans
  have hh := (fixed_footprint xs).trans he
  gcongr

end Coherent.Quotients.Fusion

end QGCT.Masking
