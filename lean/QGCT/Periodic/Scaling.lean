module

public import QGCT.Periodic.Character
public import QGCT.Spectral.Hierarchy

/-!
# Clearing both denominators of a finite spectral measurement

The mass denominators control multiplicities. The frequency
denominators control the number of letters in each alphabet.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset QGCT.Comparison QGCT.Spectral Cslib.Complexity.Ladner

variable {M : ℕ}

def denominator (k : ℕ) := (k+1)^2

def scale (z : Fin M → ℕ) := univ.lcm fun i => denominator (z i)

theorem denom_pos (k : ℕ) : 0 < denominator k := by unfold denominator; positivity

theorem scale_pos (z : Fin M → ℕ) : 0 < scale z :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ => (denom_pos _).ne')

theorem clears (z : Fin M → ℕ) (i : Fin M) : denominator (z i) ∣ scale z :=
  dvd_lcm (mem_univ _)

def letters (z : Fin M → ℕ) (i : Fin M) := scale z / denominator (z i) * (z i)^2

theorem real_letters (z : Fin M → ℕ) (i : Fin M) :
    (letters z i : ℝ) = scale z * frequency (z i) := by
  rw [letters,frequency,weight_eq,div_pow,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_div (clears z i) (by exact_mod_cast (denom_pos _).ne' : (denominator (z i) : ℝ) ≠ 0)]
  simp only [denominator,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  ring

def copies (i : Fin M) := 2^(M-(i.val+1))

theorem real_copies (i : Fin M) : (copies i : ℝ) = 2^M * mass i := by
  rw [copies,mass,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,one_div,
    ← pow_sub₀ _ (by positivity) i.isLt]

abbrev Labels (M : ℕ) := Σ i : Fin M, Fin (copies i)

def alph (z : Fin M → ℕ) (a : Labels M) := letters z a.1

def observation (z : Fin M → ℕ) (d : ℕ) := ∑ i : Fin M, mass i * frequency (z i) ^ d

theorem scale_sum (z : Fin M → ℕ) (d : ℕ) :
    ∑ a, (alph z a : ℝ)^d = 2^M*(scale z : ℝ)^d * observation z d := by
  rw [Fintype.sum_sigma,observation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [alph,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,real_copies,real_letters,
    mul_pow]
  ring

def levels (s : Bool) (i M : ℕ) (j : Fin M) := level s i (word j.val)

theorem observation_eq (s : Bool) (i M d : ℕ) :
    observation (levels s i M) d = moment (cut M) (sample s i) d := by
  rw [cut_eq]
  exact Fin.sum_univ_eq_sum_range (fun j => mass j * sample s i j ^ d) M

end QGCT.Periodic
