module

public import QGCT.Periodic.Weights
public import Mathlib.Data.ZMod.Units

/-!
# Uniform distribution of conjugates at each eigenvalue

Each primitive root of order q dividing n is carried equally often to
each primitive q-th root as units modulo n act by powering.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset

variable {n q : ℕ} [NeZero n] [NeZero q]

def exponent {n : ℕ} (u : (ZMod n)ˣ) : ℕ := u.val.val

theorem apply_two {z : ℂ} (hz : z ^ n = 1) (u v : (ZMod n)ˣ) :
    (z ^ exponent u) ^ exponent v = z ^ exponent (u * v) := by
  rw [← pow_mul]
  refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_) hz
  simp [exponent]

theorem power_conjugate {z y : ℂ} (hd : q ∣ n) (hz : IsPrimitiveRoot z q)
    (hy : IsPrimitiveRoot y q) : ∃ u : (ZMod n)ˣ, z ^ exponent u = y := by
  obtain ⟨j,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hy.pow_eq_one
  have hj := (hz.pow_iff_coprime (NeZero.pos q) j).mp hy
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime j hj)
  refine ⟨u,pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_) hz.pow_eq_one⟩
  have hm := congrArg Units.val hu
  rw [ZMod.unitsMap_val,ZMod.cast_eq_val] at hm
  exact hm

def weight (q d : ℕ) : ℚ := (primitive q d : ℚ) / Nat.totient q

theorem average {z : ℂ} (hd : q ∣ n) (hz : IsPrimitiveRoot z q) (d : ℕ) :
    (∑ u : (ZMod n)ˣ, (z ^ exponent u) ^ d) =
      (Nat.totient n : ℂ) * (weight q d : ℂ) := by
  have hs (y : ℂ) (hy : y ∈ primitiveRoots q ℂ) :
      (∑ u : (ZMod n)ˣ, (y ^ exponent u) ^ d) =
        ∑ u : (ZMod n)ˣ, (z ^ exponent u) ^ d := by
    obtain ⟨v,rfl⟩ := power_conjugate hd hz (isPrimitiveRoot_of_mem_primitiveRoots hy)
    have hn : z ^ n = 1 := (hz.pow_eq_one_iff_dvd _).mpr hd
    simp_rw [apply_two hn]
    exact Equiv.sum_comp (Equiv.mulLeft v) (fun u => (z ^ exponent u) ^ d)
  have ht (u : (ZMod n)ˣ) :
      (∑ y ∈ primitiveRoots q ℂ, (y ^ exponent u) ^ d) = (primitive q d : ℂ) := by
    have hu : (exponent u).Coprime q := (ZMod.val_coe_unit_coprime u).of_dvd_right hd
    rw [← primitive_sum (NeZero.pos q),← Finset.sum_coe_sort (primitiveRoots q ℂ),
      ← Finset.sum_coe_sort (primitiveRoots q ℂ)]
    exact Equiv.sum_comp (IsPrimitiveRoot.primitiveRootsPowEquivOfCoprime (R := ℂ) hu)
      (fun y => (y.val : ℂ) ^ d)
  have he := sum_comm (s := primitiveRoots q ℂ) (t := (univ : Finset (ZMod n)ˣ))
    (f := fun y u => (y ^ exponent u) ^ d)
  rw [sum_congr rfl hs,sum_const,Complex.card_primitiveRoots] at he
  simp_rw [ht] at he
  rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,nsmul_eq_mul] at he
  unfold weight
  push_cast
  rw [← mul_div_assoc,eq_div_iff (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'),
    mul_comm]
  exact he

end QGCT.Periodic
