module

public import QGCT.Masking.QueryDilation

/-!
# Realizing the signed empirical correlation as an address convolution

The Walsh coefficients of a signed sample list are the multipliers.
A bound on every such coefficient permits the first phase query to be
amplified by B before the rest of the translated correlation test.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent

open Rigidity QGCT.Moments

variable {n : ℕ} {Z : Type*} [Fintype Z]

theorem shifted_component (x : Space n Z) (a y : BitString n) (z : Z) (c : Bool) :
    scale n * ∑ w, wal a w * (wal w y * walsh n Z x ((w,z),c)) = x ((shift a y,z),c) := by
  have hh : walsh n Z (walsh n Z x) ((shift a y,z),c) = x ((shift a y,z),c) :=
    congrArg (fun u : Space n Z => u ((shift a y,z),c)) (walsh_involution n Z x)
  rw [walsh_apply] at hh
  rw [← hh]
  apply congrArg (scale n * ·)
  apply sum_congr rfl
  intro w _
  rw [wal_comm (shift a y),wal_shift,wal_comm a,mul_assoc]

namespace Amplifier

variable {m B : ℕ} {V : Type*} [Fintype V]

def multiplier (B : ℕ) (f : BooleanFunction n) (z : Fin m → BitString n)
    (w : BitString n) : ℝ :=
  (B:ℝ) / m * ∑ i, sign (f (z i)) * chi w (z i)

def Bounded (B : ℕ) (f : BooleanFunction n) (z : Fin m → BitString n) : Prop :=
  ∀ w, |multiplier B f z w| ≤ 1

variable {f : BooleanFunction n} {z : Fin m → BitString n}

def first (V : Type*) [Fintype V] (hb : Bounded B f z) :
    Flagged n V ≃ₗᵢ[ℂ] Flagged n V :=
  dilate V _ hb

theorem first_apply (hb : Bounded B f z)
    (x : Flagged n V) (hx : ∀ a v c, x ((a,(v,true)),c) = 0)
    (a : BitString n) (v : V) (c : Bool) :
    first V hb x ((a,(v,false)),c) =
      (B:ℂ) / m * ∑ i, tone (f (z i)) * x ((shift a (z i),(v,false)),c) := by
  rw [first,good_flag _ hb x hx]
  have hh (w : BitString n) : (multiplier B f z w : ℂ) =
      (B:ℂ) / m * ∑ i, tone (f (z i)) * wal w (z i) := by
    simp [multiplier,tone,wal]
  simp only [hh,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← shifted_component]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem apply_phases (hb : Bounded B f z) (h : BooleanFunction n)
    (x : Flagged n V) (hx : ∀ a v c, x ((a,(v,true)),c) = 0)
    (a : BitString n) (v : V) (c : Bool) {d : ℂ}
    (he : ∀ y, x ((y,(v,false)),c) = tone (h y) * d) :
    first V hb x ((a,(v,false)),c) =
      (B:ℂ) / m * (correlation f z h a : ℂ) * d := by
  rw [first_apply hb x hx]
  simp only [he,correlation,Complex.ofReal_sum,Complex.ofReal_mul,tone,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Amplifier
end Coherent

end QGCT.Masking
