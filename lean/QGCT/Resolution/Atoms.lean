module

public import QGCT.Resolution.Width

/-!
# An absolutely convergent expression for every word amplitude
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable (z : Word → Circle) (w : List Bool)

def term (j : ℕ) : ℂ := run (fiber (z (word j))) origin w 0 * ↑(mass j)

theorem terms : HasSum (term z w) (signal z () () w) := by
  let y := run (device z) (input ()) w
  let f := fun v => ⟪input () v,y v⟫_ℂ
  have hs : HasSum f (signal z () () w) := lp.hasSum_inner (input ()) y
  have hz : ∀ v ∉ Set.range (fun j => ports (j,false)), f v = 0 := by
    intro v hv
    have hx : input () v = 0 := by
      change amp v = 0
      rw [amp,ite_eq_right hv]
    unfold f
    rw [hx,inner_zero_left]
  apply ((port_injective ports false).hasSum_iff hz |>.mpr hs).congr_fun
  intro j
  change term z w j = ⟪input () (false::word j),run (device z) (input ()) w (false::word j)⟫_ℂ
  rw [term,RCLike.inner_apply,Interferometer.first,blocks,scale,index_word,Complex.conj_ofReal,
    Interferometer.bit,ite_eq_right (by decide : false ≠ true),mul_assoc,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (mass_pos j).le]

theorem unit_origin (t : Circle) : ‖run (fiber t) origin w‖ = 1 := by
  induction w with
  | nil =>
    rw [run]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [coordinates,origin]
  | cons b w ih => rw [run,LinearIsometry.norm_map,ih]

theorem term_bound (j : ℕ) : ‖term z w j‖ ≤ mass j := by
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos _)]
  exact mul_le_of_le_one_left (mass_pos _).le
    ((PiLp.norm_apply_le _ _).trans_eq (unit_origin _ _))

theorem tail_bound (M : ℕ) :
    ‖signal z () () w - ∑ j ∈ range M, term z w j‖ ≤ (1/2:ℝ)^M :=
  ((hasSum_nat_add_iff' M).mpr (terms z w)).norm_le_of_bounded
    (Spectral.tail M) (fun _ => term_bound _ _ _)

end QGCT.Resolution
