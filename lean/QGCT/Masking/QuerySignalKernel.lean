module

public import QGCT.Masking.QuerySignalRepair

/-!
# Powered two-point error bounds all derivative repairs on a common quotient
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

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

open Rigidity

theorem signed_pair_value (f : BooleanFunction n) (v : BitString n) (b : Bool) :
    moment f ![origin n,v] * sign b = 2^n - 2*(failures f v b:ℝ) := by
  have h₁ (x : BitString n) : shift x (origin n) = x := by rw [shift_comm,shift_origin]
  have he := congrArg (Int.cast (R := ℝ)) (Noise.defect_sum f v b)
  simp only [Int.cast_sum,Noise.defect,Int.cast_mul,zs_cast,Int.cast_sub,Int.cast_pow,
    Int.cast_ofNat,Int.cast_natCast] at he
  simp only [moment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,h₁,sum_mul]
  exact (sum_congr rfl fun x _ => by rw [shift_comm x v]).trans he

theorem kernel_pair_value (hg : P.Fixed g) (v : BitString n) (hv : P.drop v = origin m) :
    normalized g ![origin n,v] = 1 := by
  have hf : failures g v false = 0 := by
    have hh (x) : g (shift v x) = g x := hg _ _ (by rw [P.down,hv,shift_origin])
    simp [failures,hh]
  have he := signed_pair_value g v false
  simp [hf,sign] at he
  rw [normalized,he,div_self (by positivity)]

theorem powered_magnitude {x : ℝ} (hx : |x| ≤ 1) (h : |x^(c+1)-1| ≤ ε) :
    1-ε ≤ |x| := by
  have hu := (abs_sub_abs_le_abs_sub (1:ℝ) (x^(c+1))).trans
    ((abs_sub_comm ..).le.trans h)
  rw [abs_one,abs_pow,pow_succ] at hu
  have hv := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hx (n := c)) (abs_nonneg x)
  linarith only [hu,hv]

theorem kernel_defect (h : Near f g (c+1) 2 ε) (hg : P.Fixed g)
    (v : BitString n) (hv : P.drop v = origin m) :
    ∃ b, 2*(failures f v b:ℝ) ≤ ε*2^n := by
  let xs : Fin 2 → BitString n := ![origin n,v]
  have hx : |normalized f xs| ≤ 1 := by
    rw [normalized,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),div_le_iff₀ (by positivity),
      one_mul]
    exact absolute_moment ..
  have hh := h xs
  rw [show normalized g xs = 1 from kernel_pair_value hg v hv,one_pow] at hh
  have hu := powered_magnitude hx hh
  rw [normalized,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),le_div_iff₀ (by positivity)] at hu
  obtain ⟨b,hb⟩ : ∃ b, |moment f xs| = moment f xs * sign b := by
    rcases le_total 0 (moment f xs) with he|he
    · exact ⟨false,by simp [abs_of_nonneg he,sign]⟩
    exact ⟨true,by simp [abs_of_nonpos he,sign]⟩
  rw [hb] at hu
  refine ⟨b,?_⟩
  have ht : moment f xs * sign b = _ := signed_pair_value f v b
  linarith only [ht,hu]

theorem repair_axis (h : Near f g (c+1) 2 ε) (hg : P.Fixed g)
    (he : ε*2^n ≤ (q:ℝ)) (x : BitString n) :
    ∃ u, P.Fixed u ∧ Noise.edits (diff f x) u ≤ q := by
  apply patch_kernel
  intro v hv
  obtain ⟨b,hb⟩ := kernel_defect h hg v hv
  exact (second_light f v x b).trans (by exact_mod_cast hb.trans he)

end Coherent.Quotients.Fusion

end QGCT.Masking
