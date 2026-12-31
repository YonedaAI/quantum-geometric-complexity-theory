module

public import QGCT.Masking.Centered
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Signed square roots at odd squares

The centered Fourier coefficient is the unique square root congruent
to the weight modulo four. Along increasing odd squares the required
signs alternate. This yields a universal univariate polynomial on
the weight slice, independently of the number of input bits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity Polynomial

variable {n t : ℕ}

def oddSquare (j : ℕ) : ℝ := (2*(j:ℝ)+1)^2

def signedRoot (t j : ℕ) : ℝ := (2*(j:ℝ)+1) * (-1)^(t/2+j)

theorem oddSquare_mono : StrictMono oddSquare := by
  intro i j hij
  unfold oddSquare
  gcongr

theorem signedRoot_sq (t j : ℕ) : signedRoot t j ^ 2 = oddSquare j := by
  rw [signedRoot,mul_pow,← pow_mul,Nat.mul_comm, pow_mul]
  norm_num [oddSquare]

private theorem neg_one_mod (a b : ℕ) (h : a % 2 = b % 2) :
    (-1:ℝ)^a = (-1)^b := by
  have he (j : ℕ) : (-1:ℝ)^j = (-1)^(j%2) := by
    conv_lhs => rw [← Nat.mod_add_div j 2,pow_add,pow_mul]
    norm_num
  rw [he a,he b,h]

theorem signedRoot_exists (ho : Odd t) {a : ℕ} (ha : a ≤ t) :
    ∃ j ≤ t/2, ((t:ℝ)-2*a) * (-1)^a = signedRoot t j := by
  obtain ⟨i,hi⟩ := ho
  by_cases hl : a ≤ t/2
  · let j := t/2-a
    have hj : j ≤ t/2 := by unfold j; omega
    have he : t = 2*j+1+2*a := by unfold j; omega
    have hs : (t:ℝ) = 2*j+1+2*a := by exact_mod_cast he
    refine ⟨j,hj,?_⟩
    rw [signedRoot,neg_one_mod a (t/2+j) (by unfold j; omega),hs]
    ring
  let j := a-t/2-1
  have hj : j ≤ t/2 := by unfold j; omega
  have he : t + (2*j+1) = 2*a := by unfold j; omega
  have hs : (t:ℝ) + (2*j+1) = 2*a := by exact_mod_cast he
  refine ⟨j,hj,?_⟩
  rw [signedRoot,show (t:ℝ)-2*a = -(2*j+1) by linarith only [hs]]
  have hh : (-1:ℝ)^a = (-1)^(t/2+j) * (-1) := by
    rw [← pow_succ]
    congr 1
    unfold j
    omega
  rw [hh]
  ring

def CorrectRoot (t : ℕ) (P : Polynomial ℝ) : Prop :=
  ∀ j ≤ t/2, P.eval (oddSquare j) = signedRoot t j

def squareDecode (t : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (range (t/2+1)) oddSquare (signedRoot t)

theorem squareDecode_correct (t : ℕ) : CorrectRoot t (squareDecode t) := by
  intro j hj
  exact Lagrange.eval_interpolate_at_node _ oddSquare_mono.injective.injOn
    (mem_range.mpr (by omega))

theorem squareDecode_degree_le (t : ℕ) : (squareDecode t).natDegree ≤ t/2 := by
  simpa [squareDecode] using natDegree_le_of_degree_le
    (Lagrange.degree_interpolate_le (s := range (t/2+1)) (signedRoot t)
      oddSquare_mono.injective.injOn)

theorem centered_root {f : BooleanFunction n} (ho : Odd (Phase.count f)) (w : BitString n) :
    ∃ j ≤ Phase.count f / 2, (supportCoeff (centered f) w : ℝ) = signedRoot (Phase.count f) j := by
  rw [centered_formula]
  push_cast
  exact signedRoot_exists ho (negativeCount_le _ _)

theorem CorrectRoot.decode {f : BooleanFunction n} (ho : Odd (Phase.count f))
    {P : Polynomial ℝ} (hc : CorrectRoot (Phase.count f) P) (w : BitString n) :
    P.eval (∑ v, (pairCount f v : ℝ) * (chi w v : ℝ)) = (supportCoeff (centered f) w : ℝ) := by
  have he : (supportCoeff (centered f) w : ℝ)^2 =
      ∑ v, (pairCount f v : ℝ) * (chi w v : ℝ) := by exact_mod_cast centered_sq f w
  obtain ⟨j,hj,hr⟩ := centered_root ho w
  rw [← he,hr,signedRoot_sq,hc j hj]

end QGCT.Masking
