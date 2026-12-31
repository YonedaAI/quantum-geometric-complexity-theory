module

public import QGCT.Cycles.SatCloudLineBit

/-!
# Quadratic lower bounds forced by absence of large clouds

Sum the per-cut information across the complete raw tensor. The exact
leading constant is 1/32. A shortfall by the explicit finite-width loss
forces a common rejection paired against many disjoint positives.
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

open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}

def area (n : ℕ) := n^2/4

theorem area_step (n : ℕ) : area (n+2) = area n + (n+1) := by
  unfold area
  rw [show (n+2)^2 = n^2+4*(n+1) by ring]
  omega

theorem depth_area (n : ℕ) : ∑ k ∈ range (n+1), depth n k = area n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [depth,area]
    | 1 => decide
    | n+2 =>
      rw [sum_range_succ,show depth (n+2) (n+2) = 0 by simp [depth],add_zero,
        sum_range_succ',show depth (n+2) 0 = 0 by simp [depth],add_zero]
      have hh : ∀ k ∈ range (n+1), depth (n+2) (k+1) = depth n k + 1 :=
        fun k hk => by have := mem_range.mp hk;unfold depth;omega
      rw [sum_congr rfl hh,sum_add_distrib,ih n (by omega),sum_const,card_range,
        smul_eq_mul,mul_one,area_step]

theorem depth_real (n : ℕ) : ∑ k ∈ range (n+1), (depth n k : ℝ) = area n := by
  exact_mod_cast depth_area n

theorem price_lower (hη : η.Calibrated) (hφ : Function.Injective φ) (hf : Cap f n M)
    (hs : M < 2^r) :
    (area n : ℝ) ≤ 8*price η (φ ∘ f) n + (n+1:ℝ)*low r := by
  have ht := sum_le_sum (s := range (n+1)) fun k _ => pay_lower hη hφ hf hs k
  simpa only [price,depth_real,sum_add_distrib,← mul_sum,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using ht

theorem price_cloud (hη : η.Calibrated) (hφ : Function.Injective φ)
    (h : 8*price η (φ ∘ f) n + (n+1:ℝ)*low r < area n) :
    ∃ t ≥ 2^r, Nonempty (Cloud f n t) := by
  by_contra hw
  have hc : Cap f n (2^r-1) := fun t C => by
    have ht : ¬ 2^r ≤ t := fun h => hw ⟨_,h,⟨C⟩⟩
    omega
  exact h.not_ge (price_lower hη hφ hc (Nat.sub_lt (by positivity) (by decide)))

theorem price_upper (hη : η.Calibrated) (φ : Bool → K) (hq : 1 ≤ q) (n : ℕ) :
    8*(q:ℝ)*price η (φ ∘ answer) n ≤ ((q:ℝ)+4)*area n + (n+1:ℝ)*fees q := by
  have ht := sum_le_sum (s := range (n+1)) fun k _ => pay_upper hη φ hq n k
  simpa only [price,sum_add_distrib,← mul_sum,depth_real,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using ht

theorem assisted_price (hη : η.Calibrated) (hφ : Function.Injective φ)
    (ha : Assisted f d) (n : ℕ) :
    (area n : ℝ) ≤ 8*price η (φ ∘ f) n + (n+1:ℝ)*low (6+n.size*(d*2)) := by
  have he : sufficientPins n d-1 = 6+n.size*(d*2) := by unfold sufficientPins;omega
  rw [← he]
  exact price_lower hη hφ (fun _ C => C.bound ha) (exceeds n d)


end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
