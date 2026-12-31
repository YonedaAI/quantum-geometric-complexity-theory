module

public import QGCT.Cycles.SatCloudDensity

/-!
# The nearly full-length paired obstruction at any polynomial scale

All comparisons at length n use one raw coordinate. The number of
comparisons is polynomial for fixed exponents. Every high-agreement
positive input gives a large same-color family with that same suffix.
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

namespace Control

open Filter

def bits (d a n : ℕ) := Uniform.bits d a n+1
def address (d a n : ℕ) := Uniform.address d a n+1
def position (d a n : ℕ) := offset (address d a n) (bits d a n)
def expense (d a n : ℕ) := reserve (address d a n) (bits d a n)
def depth (d a n : ℕ) := n-expense d a n
def size (d a n : ℕ) := Uniform.rows a n*2^bits d a n

def Check (d a n : ℕ) (f : Word → Bool) :=
  Profile f (address d a n) n (depth d a n) (Uniform.rows a n) (bits d a n) ((n+1)^a)

def Frequent (d a n : ℕ) (f : Word → Bool) (x : Word) :=
  size d a n < (n+1)^a * mass f (address d a n) n (Uniform.rows a n) (bits d a n) x

theorem enough (d a n : ℕ) :
    2*(n+1)^a * (2*Uniform.cap d n) ≤ 2^bits d a n := by
  rw [bits,pow_succ]
  nlinarith only [Uniform.enough_signs d a n]

theorem fit (d a : ℕ) (hn : 1 ≤ n) :
    Uniform.rows a n*(bits d a n+1) ≤ 2^address d a n := by
  have he : bits d a n+1 ≤ Uniform.bits d a n*2 := by unfold bits Uniform.bits;omega
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [address,pow_succ,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Uniform.enough_names d a hn).le

theorem rate (d a n : ℕ) :
    depth d a n * (2*(n+1)^a) ≤ Uniform.rows a n*scale (address d a n) := by
  refine (Nat.mul_le_mul_right _ (show depth d a n ≤ n+1 by unfold depth;omega)).trans ?_
  rw [mul_comm (n+1)]
  exact Nat.le_mul_of_pos_right _ (by unfold scale;positivity)

theorem count (d a n : ℕ) :
    size d a n ≤ 2^(9+(d*2+a)) * (n+1)^((d*2+a)+a+1) := by
  rw [size,bits,pow_succ,← mul_assoc]
  refine (Nat.mul_le_mul_right 2 (Uniform.count d a n)).trans ?_
  rw [show 9+(d*2+a)=8+(d*2+a)+1 by omega,pow_succ 2]
  exact le_of_eq (by ring)

theorem eventual (d a : ℕ) : ∀ᶠ n : ℕ in atTop, 1+expense d a n ≤ n := by
  let b := fun s : ℕ => s*(a+2)+(2*Uniform.exponent d a).size+1
  have hp : PolynomiallyBounded (fun s : ℕ =>
      2*(1+((7+s*(d*2+a)+1+2)*(8*b s+19)+620))) := by unfold b;fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u),eventually_ge_atTop 1] with n hn hn'
  exact Nat.le_of_mul_le_mul_left
    ((hu _ (Nat.lt_size.mpr hn).le).le.trans (length_power hn')) (by decide : 0 < 2)

theorem profile_cap {d a : ℕ} (h : Cap f n (Uniform.cap d n))
    (hn : 1+expense d a n ≤ n) : Check d a n f := by
  have hs := Uniform.enough_signs d a n
  have hh : Uniform.cap d n < 2^bits d a n := by
    rw [bits,pow_succ]
    exact ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*(n+1)^a)).trans_lt hs).trans_le
      (Nat.le_mul_of_pos_right _ (by decide))
  refine profile h (by unfold Uniform.rows;positivity) hh (fit d a (by omega))
    (Nat.sub_add_cancel (by omega : expense d a n ≤ n)).le (rate d a n) ?_
  exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans
    (enough d a n)

theorem assisted (ha : Assisted f d) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, Check d a n f := by
  filter_upwards [eventual d a] with n hn
  exact profile_cap (fun _ C => C.bound ha) hn

theorem same_color {a : ℕ} {x : Word} (hn : 1+expense d a n ≤ n)
    (hx : x.length ≤ depth d a n) (hp : x ∈ sat.language)
    (he : Frequent d a n f x) :
    ∃ t > Uniform.cap d n, Nonempty (Pairs f n (position d a n) t x) :=
  force_pairs (fit d a (by omega)) (Nat.sub_add_cancel (by omega : expense d a n ≤ n)).le
    (rate d a n) (enough d a n) hx hp he

theorem arbitrary_clouds (h : ∀ d : ℕ, ∃ a : ℕ,
      ∃ᶠ n : ℕ in atTop, ∃ x : Word,
        x.length ≤ depth d a n ∧ x ∈ sat.language ∧ Frequent d a n f x)
    (e p N : ℕ) :
    ∃ n ≥ N, ∃ k t : ℕ, ∃ x : Word, t > p*(n+1)^e ∧ Nonempty (Pairs f n k t x) := by
  let d := e+p
  obtain ⟨a,ha⟩ := h d
  obtain ⟨n,⟨x,hx,hp,he⟩,hn,hu,hp'⟩ := (ha.and_eventually
    ((eventual d a).and ((eventually_ge_atTop N).and (eventually_ge_atTop 1)))).exists
  obtain ⟨t,ht,hP⟩ := same_color hn hx hp he
  refine ⟨n,hu,_,t,x,lt_of_le_of_lt ?_ ht,hP⟩
  have hh : p ≤ (n+1)^p :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (n+1)^p*(n+1)^e := Nat.mul_le_mul_right _ hh
    _ = (n+1)^d := by rw [← pow_add,add_comm p e]
    _ ≤ (n+1)^(d*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide : 0 < 36)

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
