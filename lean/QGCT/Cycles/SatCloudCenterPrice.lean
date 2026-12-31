module

public import QGCT.Cycles.SatCloudCenterRank

/-!
# A quadratic correction to the line-price lower bound

The peak of the rank profile can drop in a central interval. Summing
the exact remaining area makes the loss quadratic in the length of the
pin block, plus an absolute term linear in n.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Center
open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}


theorem count_inner (n j : ℕ) :
    ∑ k ∈ range (n+1), (if j < depth n k then 1 else 0 : ℕ) = n-j-(j+1) := by
  rw [← sum_filter]
  have he : (range (n+1)).filter (fun k => j < depth n k) = Ico (j+1) (n-j) := by
    ext k
    rw [mem_filter,mem_range,depth,mem_Ico]
    omega
  rw [he,sum_const,Nat.card_Ico,smul_eq_mul,mul_one]

theorem clipped (hj : 2*j ≤ n) :
    ∑ k ∈ range (n+1), min (depth n k) j = j*(n-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh (k : ℕ) : min (depth n k) (j+1) =
        min (depth n k) j + (if j < depth n k then 1 else 0 : ℕ) := by
      split <;> omega
    simp only [hh,sum_add_distrib,ih (by omega),count_inner]
    rw [show n-j = n-(j+1)+1 by omega,add_mul,mul_add]
    omega

theorem span_sum (n r : ℕ) :
    ∑ k ∈ range (n+1), (span n r k : ℝ) = (radius n r : ℝ)*(n-(radius n r : ℝ)) := by
  have hr : 2*radius n r ≤ n := by unfold radius;omega
  rw [← Nat.cast_sub (by omega : radius n r ≤ n)]
  unfold span
  exact_mod_cast clipped hr

theorem profile (n r : ℕ) :
    (n:ℝ)^2 ≤ 4*radius n r*(n-(radius n r : ℝ)) + ((overhead r:ℝ)+1)^2 := by
  have he : (n:ℝ)-2*radius n r ≤ (overhead r:ℝ)+1 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ overhead r+1+2*radius n r by unfold radius;omega)
  have hh : 0 ≤ (n:ℝ)-2*radius n r :=
    sub_nonneg.mpr (by exact_mod_cast (show 2*radius n r ≤ n by unfold radius;omega))
  nlinarith only [pow_le_pow_left₀ hh he 2]

theorem lower (hη : η.Calibrated) (hφ : Function.Injective φ)
    (hf : Cap f n M) (hs : M < 2^r) :
    (n:ℝ)^2 ≤ 32*price η (φ ∘ f) n + ((overhead r:ℝ)+1)^2 + 168*(n+1:ℝ) := by
  have hh := sum_le_sum (s := range (n+1)) fun k _ => estimate hη hφ hf hs k
  rw [span_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hh
  unfold price
  nlinarith only [hh,profile n r]

theorem discount (hη : η.Calibrated) (hφ : Function.Injective φ)
    (h : 32*price η (φ ∘ f) n + ((overhead r:ℝ)+1)^2 + 168*(n+1:ℝ) < (n:ℝ)^2) :
    ∃ t ≥ 2^r, Nonempty (Cloud f n t) := by
  by_contra hw
  have hc : Cap f n (2^r-1) := fun t C => by
    have ht : ¬ 2^r ≤ t := fun h => hw ⟨_,h,⟨C⟩⟩
    omega
  exact h.not_ge (lower hη hφ hc (Nat.sub_lt (by positivity) (by decide)))


end Center

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
