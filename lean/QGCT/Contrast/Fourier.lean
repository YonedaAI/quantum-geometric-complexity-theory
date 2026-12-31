module

public import QGCT.Contrast.Spectrum

/-!
# Sine cancellation and the shifted cosine response
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real
variable {n : ℕ} [NeZero n]
def magnitude (n : ℕ) : Board n := Matrix.of fun i j => |rot i j|

theorem freq_period (k : ℕ) (x : ℝ) : freq k (x+π) = freq k x + (k:ℝ)*(2*π) := by
  unfold freq
  ring

theorem freq_sine (k : ℕ) : (∑ a : Fin n, weight a * sin (freq k (node a))) = 0 := by
  have hh := Equiv.sum_comp (Fin.revPerm (n:=n)) (fun a => weight a * sin (freq k (node a)))
  have he (a : Fin n) : weight (Fin.rev a) * sin (freq k (node (Fin.rev a))) =
      -(weight a * sin (freq k (node a))) := by
    rw [weight,flipped,sin_pi_sub,show π - node a = -node a + π by ring,
      freq_period,sin_add_nat_mul_two_pi,show freq k (-node a) = -freq k (node a) by
        unfold freq;ring,sin_neg,mul_neg]
    rfl
  change (∑ a : Fin n, weight (Fin.rev a) * sin (freq k (node (Fin.rev a)))) = _ at hh
  simp only [he,sum_neg_distrib] at hh
  linarith

theorem cosine_column (k : ℕ) (j : Fin n) :
    (∑ i, magnitude n i j * cos (freq k (θ i j))) = level n k := by
  let f (x : ℝ) := |(n:ℝ)⁻¹ / sin x| * cos (freq k x)
  have hf (x : ℝ) : f (x+π) = f x := by
    unfold f
    rw [sin_add_pi,div_neg,abs_neg,freq_period,cos_add_nat_mul_two_pi]
  refine (cycle_sum f hf j).trans (sum_congr rfl fun i _ => ?_)
  exact congrArg (· * cos (freq k (node i))) (abs_of_pos (weight_pos i))

theorem sine_column (k : ℕ) (j : Fin n) :
    (∑ i, magnitude n i j * sin (freq k (θ i j))) = 0 := by
  let f (x : ℝ) := |(n:ℝ)⁻¹ / sin x| * sin (freq k x)
  have hf (x : ℝ) : f (x+π) = f x := by
    unfold f
    rw [sin_add_pi,div_neg,abs_neg,freq_period,sin_add_nat_mul_two_pi]
  refine (cycle_sum f hf j).trans (Eq.trans ?_ (freq_sine (n:=n) k))
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (· * sin (freq k (node i))) (abs_of_pos (weight_pos i))

def phase (j l : Fin n) := ((j.val:ℝ)-l.val)*gap n

omit [NeZero n] in
theorem phase_add (k : ℕ) (i j l : Fin n) :
    freq k (θ i l) = freq k (θ i j) + freq k (phase j l) := by
  unfold freq θ angle phase
  ring

theorem cosine_response (k : ℕ) (j l : Fin n) :
    (∑ i, magnitude n i j * cos (freq k (θ i l))) =
      level n k * cos (freq k (phase j l)) := by
  simp only [phase_add k _ j l,cos_add,mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul,
    cosine_column,sine_column,zero_mul,sub_zero]

theorem sine_response (k : ℕ) (j l : Fin n) :
    (∑ i, magnitude n i j * sin (freq k (θ i l))) =
      level n k * sin (freq k (phase j l)) := by
  simp only [phase_add k _ j l,sin_add,mul_add,←mul_assoc,sum_add_distrib,←sum_mul,
    cosine_column,sine_column,zero_mul,zero_add]
end QGCT.Contrast
