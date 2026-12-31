module

public import QGCT.Cycles.SatCloudUniversal

/-!
# Polynomially many universal comparisons with inverse-polynomial error

The name width is linear in the bit length of n. A fixed comparison
family indexed only by n and exponents d,a therefore reaches through
n minus a quadratic polynomial in that bit length.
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

namespace Uniform

open Filter

def bits (d a n : ℕ) := 7+n.size*(d*2+a)
def exponent (d a : ℕ) := 7+(d*2+a)
def address (d a n : ℕ) := n.size*(a+2)+(2*exponent d a).size
def rows (a n : ℕ) := 2*(n+1)^a*(n+1)
def expense (d a n : ℕ) := border (address d a n) (bits d a n)
def depth (d a n : ℕ) := n-expense d a n
def test (d a n : ℕ) (f : Word → Bool) :=
  Panel f (address d a n) n (depth d a n) (rows a n) (bits d a n) ((n+1)^a)
def cap (d n : ℕ) := 36*(n+1)^(d*2)

theorem enough_signs (d a n : ℕ) : 2*(n+1)^a * cap d n < 2^bits d a n := by
  calc
    _ = 72*(n+1)^(d*2+a) := by unfold cap;rw [pow_add];ring
    _ < 2^7*(n+1)^(d*2+a) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ 2^7*(2^n.size)^(d*2+a) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.size_le.mp le_rfl : n+1 ≤ 2^n.size) _)
    _ = _ := by rw [bits,pow_add 2,pow_mul 2 n.size]

theorem enough_names (d a : ℕ) (hn : 1 ≤ n) :
    rows a n*bits d a n < 2^address d a n := by
  have hb : bits d a n ≤ (n+1)*exponent d a := by
    unfold bits exponent
    nlinarith only [Nat.mul_le_mul_right (d*2+a) (Nat.size_le_self n),hn,Nat.zero_le d,
      Nat.zero_le a]
  have hh : 2*exponent d a < 2^(2*exponent d a).size := Nat.size_le.mp le_rfl
  calc
    _ ≤ rows a n * ((n+1)*exponent d a) := Nat.mul_le_mul_left _ hb
    _ = (n+1)^(a+2)*(2*exponent d a) := by unfold rows;rw [pow_add];ring
    _ < (n+1)^(a+2)*2^(2*exponent d a).size := Nat.mul_lt_mul_of_pos_left hh (by positivity)
    _ ≤ (2^n.size)^(a+2)*2^(2*exponent d a).size :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.size_le.mp le_rfl : n+1 ≤ 2^n.size) _)
    _ = _ := by rw [address,pow_add 2,pow_mul 2 n.size]

theorem count (d a n : ℕ) :
    rows a n * 2^bits d a n ≤ 2^(8+(d*2+a)) * (n+1)^((d*2+a)+a+1) := by
  have hn : 2^n.size ≤ 2*(n+1) := by
    by_cases h : n = 0
    · subst n;decide
    exact (length_power (by omega : 1 ≤ n)).trans (by omega)
  rw [bits,pow_add 2,pow_mul 2 n.size]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))).trans ?_
  unfold rows
  rw [mul_pow,pow_add 2 8,pow_succ (n+1),pow_add (n+1)]
  exact le_of_eq (by ring)

theorem eventual (d a : ℕ) :
    ∀ᶠ n : ℕ in atTop, 8*address d a n+19+expense d a n ≤ n := by
  let b := fun s : ℕ => s*(a+2)+(2*exponent d a).size
  have hp : PolynomiallyBounded (fun s : ℕ =>
      2*(8*b s+19+((7+s*(d*2+a))*(8*b s+19)+24))) := by unfold b;fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u),eventually_ge_atTop 1] with n hn hn'
  exact Nat.le_of_mul_le_mul_left
    ((hu _ (Nat.lt_size.mpr hn).le).le.trans (length_power hn')) (by decide : 0 < 2)

theorem uniform {d a n : ℕ} (h : Cap f n (cap d n))
    (hn : 8*address d a n+19+expense d a n ≤ n) : test d a n f := by
  have hr := enough_names d a (by omega : 1 ≤ n)
  have hq : 0 < rows a n := by unfold rows;positivity
  have hu := enough_signs d a n
  apply h.panel ((Nat.le_mul_of_pos_left _ hq).trans_lt hr)
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*(n+1)^a)).trans_lt hu) hr.le
  · unfold depth
    omega
  · change n-expense d a n + expense d a n ≤ n
    omega
  · have he : depth d a n ≤ n+1 := (Nat.sub_le ..).trans (Nat.le_succ n)
    refine (Nat.mul_le_mul_right (2*(n+1)^a) he).trans ?_
    rw [mul_comm (n+1)]
    exact Nat.le_mul_of_pos_right _ (by unfold scale;positivity)
  exact hu.le

theorem assisted (ha : Assisted f d) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, test d a n f := by
  filter_upwards [eventual d a] with n hn
  exact uniform (fun _ C => C.bound ha) hn

end Uniform

end Suffix

end CloudGeometry

end QGCT.Cycles
