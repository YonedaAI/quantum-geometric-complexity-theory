module

public import QGCT.Periodic.Order
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Characters of primitive cycles

A full cycle has a simple divisibility test. Möbius inversion gives the
integer trace of its primitive component, including at degree zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset ArithmeticFunction

def block (q d : ℕ) : ℤ := if q ∣ d then q else 0

def primitive (q d : ℕ) : ℤ :=
  ∑ k ∈ q.divisors, moebius (q / k) * block k d

theorem cycle_sum {q : ℕ} (hq : 0 < q) (d : ℕ) :
    (∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z ^ d) = (block q d : ℂ) := by
  let : NeZero q := ⟨hq.ne'⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hsum : (∑ j ∈ range q, (ζ ^ d) ^ j) =
      ∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z ^ d := by
    refine sum_bij (fun j _ => ζ ^ j) ?_ ?_ ?_ ?_
    · intro j _
      apply (Polynomial.mem_nthRootsFinset hq _).mpr
      rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    · exact fun _ hi _ hj he => hζ.pow_inj (mem_range.mp hi) (mem_range.mp hj) he
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hq _).mp hz)
      exact ⟨j,mem_range.mpr hj,rfl⟩
    · intro j _
      rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [← hsum,block]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd d).mpr h]
    simp
  · have hne := mt (hζ.pow_eq_one_iff_dvd d).mp h
    rw [geom_sum_eq hne,← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,sub_self,zero_div]
    simp

theorem primitive_sum {q : ℕ} (hq : 0 < q) (d : ℕ) :
    (∑ z ∈ primitiveRoots q ℂ, z ^ d) = (primitive q d : ℂ) := by
  have h (n : ℕ) (hn : 0 < n) :
      (∑ i ∈ n.divisors, ∑ z ∈ primitiveRoots i ℂ, z ^ d) = (block n d : ℂ) := by
    rw [← cycle_sum hn d, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    exact (sum_biUnion (fun _ _ _ _ h => IsPrimitiveRoot.disjoint h)).symm
  have he := sum_eq_iff_sum_mul_moebius_eq.mp h q hq
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (moebius a : ℂ) * (block b d : ℂ))] at he
  rw [← he,primitive]
  push_cast
  rfl

theorem primitive_zero {q : ℕ} (hq : 0 < q) : primitive q 0 = Nat.totient q := by
  apply Int.cast_injective (α := ℂ)
  rw [← primitive_sum hq]
  simp [Complex.card_primitiveRoots]

end QGCT.Periodic
