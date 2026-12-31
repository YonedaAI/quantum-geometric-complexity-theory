module

public import QGCT.Interferometer.Device

/-!
# Each address evolves independently and parity forbids odd returns
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open QGCT.Tomography QGCT.Rotor

namespace QGCT.Interferometer

open QGCT.Spectral Cslib.Complexity.Ladner

def scale (v : Word) : ℂ := ↑(Real.sqrt (mass (index v)))

theorem scale_ne (v : Word) : scale v ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mass_pos _)).ne'

theorem dark : input () [] = 0 := by
  change amp [] = 0
  rw [amp,ite_eq_right]
  rintro ⟨i,hi⟩
  simp at hi

theorem first (v : Word) : input () (false::v) = scale v := by
  change amp (false::v) = _
  simpa only [port,word_index,scale] using amp_port (index v)

theorem second (v : Word) : input () (true::v) = 0 := by
  change amp (true::v) = _
  rw [amp,ite_eq_right]
  rintro ⟨i,hi⟩
  simp at hi

def origin : Plane := !₂[1,0]
def bit (b : Bool) : Fin 2 := if b then 1 else 0

variable (z : Word → Circle)

theorem idle (w : List Bool) : run (device z) (input ()) w [] = 0 := by
  induction w with
  | nil => exact dark
  | cons b w ih =>
    cases b <;> simp [run,apply_false,apply_true,twist,ih]

theorem blocks (w : List Bool) (b : Bool) (v : Word) :
    run (device z) (input ()) w (b::v) =
    run (fiber (z v)) origin w (bit b) * scale v := by
  induction w generalizing b with
  | nil => cases b <;> simp [run,origin,bit,first,second]
  | cons a w ih =>
    cases a <;> cases b <;>
      simp [run,apply_false,apply_true,Comparison.flip,ih,bit,fiber,spin,twist,mul_assoc]
    exact Or.inl (by rw [← Circle.coe_inv,Circle.coe_inv_eq_conj])

theorem parity (w : List Bool) (b : Bool) (v : Word) (h : w.length % 2 ≠ b.toNat) :
    run (device z) (input ()) w (b::v) = 0 := by
  induction w generalizing b with
  | nil => cases b <;> simp_all [run,second]
  | cons a w ih =>
    have h₁ : w.length % 2 ≠ (!b).toNat := by
      rw [List.length_cons] at h
      cases b <;> simp_all only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] <;>
        omega
    cases a <;> simp [run,apply_false,apply_true,Comparison.flip,ih _ h₁]

theorem selection : Graded (signal z) := by
  rintro ⟨⟩ ⟨⟩ w hw
  rw [signal,table,lp.inner_eq_tsum]
  rw [← tsum_zero (β := Word) (α := ℂ)]
  refine tsum_congr fun v => ?_
  cases v with
  | nil => rw [dark,inner_zero_left]
  | cons b v =>
    cases b
    · rw [parity z w false v (by simp [hw]),inner_zero_right]
    rw [second,inner_zero_left]

end QGCT.Interferometer
