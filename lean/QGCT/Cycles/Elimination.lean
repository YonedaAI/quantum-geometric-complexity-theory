module

public import QGCT.Cycles.CertificatePrice

/-!
# Equivalence of polynomial inverse bounds and universal witness elimination

The quantifiers are nonuniform. One exponent works for all widths and
all predicate descriptions. These are reductions between assertions,
without assuming either assertion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

open Masking (witnessCost)
open Certificate

/-- Gate cost after eliminating a block of universally quantified input bits. -/
def Elimination : Prop :=
  ∃ d : ℕ, ∀ (n h : ℕ) (f : BooleanFunction n),
    Moments.size f ≤ (n+h+witnessCost h (2^h) f+2)^d

/-- Inverse bound for arbitrary binary pools over the two-element field. -/
def BinaryInverse : Prop :=
  ∃ d : ℕ, ∀ (n r b : ℕ) (J : Type) (P : BinaryPool (Fin n) (Fin r) J)
    (M : Set (Fin n) → Prop), Realizes (ZMod 2) P b M →
      Moments.size (predicate M) ≤ (n+r+2)^d

/-- Restrict to normalized pools and the same minimum formula over all fields. -/
def UniformInverse : Prop :=
  ∃ d : ℕ, ∀ (n r b : ℕ) (E : Form (Fin n) (Fin r))
    (M : Set (Fin n) → Prop), Monotone M →
      (∀ (K : Type) [Field K], Realizes K E.pool b M) →
        Moments.size (predicate M) ≤ (n+r+2)^d

theorem uniform_of_binary (hb : BinaryInverse) : UniformInverse := by
  obtain ⟨d,hd⟩ := hb
  exact ⟨d,fun n r b E M _ hp => hd n r b _ E.pool M (hp (ZMod 2))⟩

theorem forward_envelope {n r h g : ℕ} (hr : r ≤ 16*n+48*h+192*g+20) (d : ℕ) :
    n+(n+n+r+2)^d ≤ (n+h+g+2)^(9*d+1) := by
  let L := n+h+g+2
  have hl : 2 ≤ L := by unfold L; omega
  have hlarge : 192 ≤ L^8 := le_trans (by decide : 192 ≤ 2^8)
    (Nat.pow_le_pow_left hl 8)
  have hbase : n+n+r+2 ≤ L^9 := by
    rw [pow_succ]
    exact le_trans (by unfold L; omega : n+n+r+2 ≤ 192*L)
      (Nat.mul_le_mul_right L hlarge)
  have hone : 1 ≤ (L^9)^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ n*(L^9)^d+(L^9)^d := Nat.add_le_add
      (by simpa using Nat.mul_le_mul_left n hone) (Nat.pow_le_pow_left hbase d)
    _ = (L^9)^d*(n+1) := by ring
    _ ≤ (L^9)^d*L := Nat.mul_le_mul_left _ (by unfold L; omega)
    _ = _ := by rw [← pow_mul,← pow_succ]

theorem elimination_of_uniform (hu : UniformInverse) : Elimination := by
  obtain ⟨d,hd⟩ := hu
  refine ⟨9*d+1,fun n h f => ?_⟩
  obtain ⟨r,b,hr,_,E,M,hm,hf,hp⟩ := witness_price.{0} f h
  have hh : Moments.size f ≤ n+Moments.size (predicate M) := by
    rw [hf]
    exact restrict_size (n:=n) (predicate M)
  exact hh.trans ((Nat.add_le_add_left (hd _ _ _ E M hm hp) n).trans
    (forward_envelope hr d))

theorem reverse_envelope {n r b : ℕ} (hb : b ≤ r) :
    n+width r b+verificationCost n r b+2 ≤ (n+r+2)^7 := by
  let L := n+r+2
  have hl : 2 ≤ L := by unfold L; omega
  have hr : r ≤ L := by unfold L; omega
  have hc : 5*r+5*b+2*n+26 ≤ 13*L := by unfold L; omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hr hr) hc
  have hw : width r b ≤ 4*L^2 := by
    rw [width_eq]
    have hb' := hb.trans hr
    nlinarith [Nat.mul_le_mul hr hr,Nat.mul_le_mul hr hb']
  have hbig : 16 ≤ L^4 := le_trans (by decide : 16 ≤ 2^4)
    (Nat.pow_le_pow_left hl 4)
  have htail : n+4 ≤ L^3 := by
    have hn : n+4 ≤ 2*L := by unfold L; omega
    rw [pow_succ]
    exact hn.trans (Nat.mul_le_mul_right L (by nlinarith))
  unfold verificationCost
  calc
    _ ≤ 16*L^3 := by
      nlinarith [Nat.mul_le_mul_right (L^2) hl]
    _ ≤ L^4*L^3 := Nat.mul_le_mul_right _ hbig
    _ = _ := by rw [← pow_add]

theorem binary_of_elimination (he : Elimination) : BinaryInverse := by
  obtain ⟨d,hd⟩ := he
  refine ⟨7*d,fun n r b J P M hp => ?_⟩
  apply (hd n (width r b) (predicate M)).trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact (Nat.add_le_add_right (Nat.add_le_add_left (universal_cost hp) _) _).trans
    (reverse_envelope (Certificate.base_le hp))

theorem binary_iff_elimination : BinaryInverse ↔ Elimination :=
  ⟨elimination_of_uniform ∘ uniform_of_binary,binary_of_elimination⟩

theorem uniform_iff_elimination : UniformInverse ↔ Elimination :=
  ⟨elimination_of_uniform,uniform_of_binary ∘ binary_of_elimination⟩

end Quantified

end Switching

end QGCT.Cycles
