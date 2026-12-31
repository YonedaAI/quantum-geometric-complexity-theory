module

public import QGCT.Chirality.Lower

/-!
# Linear sample complexity for finite precision dimension tests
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

variable {z : Word → Circle} {d : ℕ} {B : Experiment E} {y : E} {ε p : ℝ}

theorem receive (hz : ∀ v, 0 ≤ (z v:ℂ).im)
    (J : Fin (d+1) → ℕ) (hj : ∀ i, z (word (J i)) = clock i.val)
    (hp : ∀ i, p ≤ mass (J i)) (hε : 0 ≤ ε) (he : ε < p * (4/5))
    (h : Samples (device z) B (input ()) y (period d) ε) :
    Positive B (fun j => packet B y (pulse d j)) := by
  intro a ha
  rw [packet_sum]
  have hl := lower hz a J hj hp
  have hh := (h.form (combine a)).trans (mul_le_mul_of_nonneg_right (envelope a) hε)
  linarith [mul_lt_mul_of_pos_left he (energy_pos ha)]

def label (s : Bool) (i : ℕ) : Word → Circle := clock ∘ level s i

variable {s : Bool} {i n : ℕ}

theorem necessary [FiniteDimensional ℂ E]
    (hm : Torsion.Meets (Torsion.stream s i) (2*n+1) d)
    (hε : 0 ≤ ε) (he : ε < mass (2*n) * (4/5))
    (h : Samples (device (label s i)) B (input ()) y (period d) ε) :
    2*(d+1) ≤ finrank ℂ E := by
  obtain ⟨j,hj,hv⟩ := hm
  have hh (k : Fin (d+1)) :=
    earlier_levels hv (by omega : j ≤ 2*n) k.val (Nat.le_of_lt_succ k.isLt)
  choose J ha hb using hh
  have hz (v : Word) : 0 ≤ (label s i v : ℂ).im := (by norm_num : (0:ℝ) ≤ 4/5).trans (oriented _)
  have hc (k : Fin (d+1)) : label s i (word (J k)) = clock k.val :=
    congrArg clock (hb k)
  have hd (k : Fin (d+1)) : mass (2*n) ≤ mass (J k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right (ha k) 1)
  have ht := doubled _ _ (receive hz J hc hd hε he h)
  rwa [Fintype.card_fin] at ht

end QGCT.Chirality
