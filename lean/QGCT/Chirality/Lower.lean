module

public import QGCT.Chirality.Ports

/-!
# A sharp lower estimate from the occupied clock modes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {K d : ℕ} {z : Word → Circle}

theorem power_at (c : Fin K → ℂ) (j : ℕ) :
    part z (packet (device z) (input ()) c) (false::word j) =
      ‖evaluate c (z (word j))‖^2 * (mass j * (z (word j):ℂ).im) := by
  rw [row,amplitude,norm_mul,mul_pow,Interferometer.scale,index_word,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (mass_pos _).le,mul_assoc]

theorem contributions (c : Fin K → ℂ) (hz : ∀ v, 0 ≤ (z v:ℂ).im)
    (S : Finset Word) :
    ∑ v ∈ S, part z (packet (device z) (input ()) c) v ≤
      current (device z) (packet (device z) (input ()) c) := by
  let x := packet (device z) (input ()) c
  have hh := Complex.imCLM.hasSum (lp.hasSum_inner x (motion (device z) x))
  exact sum_le_hasSum S (fun j _ => positive_parts z c hz j) hh

theorem lower (hz : ∀ v, 0 ≤ (z v:ℂ).im) (a : Fin (d+1) → ℂ)
    (J : Fin (d+1) → ℕ) (hj : ∀ i, z (word (J i)) = clock i.val)
    {p : ℝ} (hp : ∀ i, p ≤ mass (J i)) :
    energy a * (p * (4/5)) ≤
      current (device z) (packet (device z) (input ()) (combine a)) := by
  let support (i : Fin (d+1)) := false :: word (J i)
  have hi : Function.Injective support := by
    intro i j he
    have ht : word (J i) = word (J j) := (List.cons.inj he).2
    apply Fin.ext
    apply clock_inj
    rw [← hj,← hj,ht]
  refine le_trans ?_ (contributions _ hz (univ.image support))
  rw [sum_image hi.injOn,← price a,sum_mul]
  apply sum_le_sum
  intro i _
  unfold support
  rw [power_at,hj]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hp i) (oriented i.val) (by norm_num) (mass_pos _).le) (sq_nonneg _)

end QGCT.Chirality
