module

public import QGCT.Joint.Transfer
public import QGCT.Resilience.Price

/-!
# Exact reconstruction cost with distortion at any finite place
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {A E : Type*} [Fintype A] [Fintype E] {V : E → Matrix A (Sector f n b) ℂ}
open TensorPricing
open Resilience
variable {D : Type*} [PseudoMetricSpace D] {ε : ℝ}

/-- Test only words of the specified length carrying the public label. -/
def samples (f : Word → Bool) (n : ℕ) (b : Bool) : Finset (BitString n) :=
  univ.filter fun u => f (List.ofFn u) = b

theorem distinguished (f : Word → Bool) (n : ℕ) (b : Bool) :
    DistinctOn (phase f n b) (samples f n b) := by
  intro i j hh
  apply Subtype.ext
  funext u
  by_cases hu : f (List.ofFn u) = b
  · exact hh u (mem_filter.mpr ⟨mem_univ _,hu⟩)
  obtain ⟨v,rfl⟩ := onto f n b i
  obtain ⟨w,rfl⟩ := onto f n b j
  simp [sector,replies,hu]

def costs (v : Place k) (x y : D) (f : Word → Bool) (n : ℕ) (b : Bool) (ε : ℝ) :=
  Resilience.budget x y (fun u => atPlace k p v (phase f n b u)) (samples f n b) ε

theorem approximate {v : Place k} (hv : Odd (degree v)) (he : 0 ≤ ε) (x y : D)
    (f : Word → Bool) (n : ℕ) (b : Bool) :
    IsLeast (costs k p v x y f n b ε) (dist x y * bits (demand ε (width f n b))) := by
  simp only [costs,odd k p hv]
  exact Resilience.price (distinguished f n b) he x y

theorem free_even {v : Place k} (hv : Even (degree v)) (he : 0 ≤ ε) (x y : D)
    (f : Word → Bool) (n : ℕ) (b : Bool) :
    IsLeast (costs k p v x y f n b ε) 0 := by
  simp only [costs,even k p hv]
  exact no_signal _ he x y

theorem free_erasure (v : Place k) (he : 1 ≤ ε) (x y : D)
    (f : Word → Bool) (n : ℕ) (b : Bool) :
    IsLeast (costs k p v x y f n b ε) 0 := by
  rcases Nat.even_or_odd (degree v) with h|h
  · exact free_even k p h (zero_le_one.trans he) x y f n b
  have hd : demand ε (width f n b) = 1 := by
    refine max_eq_left (Nat.ceil_le.mpr ?_)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity)).trans
      (by positivity)
  simpa only [hd,bits_one,mul_zero] using approximate k p h (zero_le_one.trans he) x y f n b
end QGCT.Joint
