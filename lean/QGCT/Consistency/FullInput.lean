module

public import QGCT.Consistency.ScaleCloud

/-!
# A quantitative floor for every successful full-input preprocessor

A single bit may be any function of the whole word. At each length,
subtract a logarithmic term in the number of coherent queries and
an additional iterated logarithm factor. The square of the remainder
is bounded by thirty-two times the deterministic sequential price
of that bit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

open Filter Asymptotics

variable {t : ℕ}

def pins (t : ℕ) := 2*t.size+7

def allowance (t : ℕ) := extent (pins t) + 16*(pins t).size + 331

theorem beyond (t : ℕ) : 36*t^2 < 2^(pins t-1) := by
  have hu : t < 2^t.size := Nat.size_le.mp le_rfl
  rw [show pins t-1 = 6 + t.size*2 by unfold pins; omega,pow_add,pow_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 36 ≤ 2^6 by decide))
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hu (by decide)) (Nat.two_pow_pos _))

theorem additive (ha : AssistedAt f m t) :
    (m-allowance t)^2 ≤ 32*price {w | f w = true} m := by
  by_cases hm : allowance t ≤ m
  · have hs := (tradeoff (r := pins t) (by unfold pins; omega) hm ha).resolve_right
      (beyond t).not_ge
    exact (Nat.pow_le_pow_left (by unfold allowance; omega) 2).trans hs
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm)]
  simp

theorem floor (ha : Relay.Assisted f d) (m : ℕ) :
    (m-allowance ((m+1)^d))^2 ≤ 32*price {w | f w = true} m :=
  additive (fun b => ha m b)

theorem beyond_poly (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, 36*((m+1)^d)^2 < 2^(quota m-1) := by
  have hh : PolynomiallyBounded (fun n => ((n+1)*(d*2)+8)*(32*(n+6))) := by fun_prop
  obtain ⟨a,ha⟩ := eventually_atTop.mp hh.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^a)] with m hm
  have hs : a < m.size := Nat.lt_size.mpr hm
  have he := (ha (m.size-1) (by omega)).trans_le (Nat.lt_size.mp (by omega : m.size-1 < m.size))
  have hl : m.size*(d*2)+8 ≤ quota m := by
    unfold quota
    rw [Nat.le_div_iff_mul_le (by omega)]
    simpa only [Nat.sub_add_cancel (show 1 ≤ m.size by omega),
      show m.size-1+6 = m.size+5 by omega] using he.le
  have hn : m+1 ≤ 2^m.size := Nat.size_le.mp le_rfl
  calc
    _ ≤ 2^6 * ((2^m.size)^d)^2 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _)
    _ = 2^(6 + m.size*(d*2)) := by rw [pow_add,pow_mul,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem required (ha : Relay.Assisted f d) :
    ∀ᶠ m : ℕ in atTop, m^2 ≤ 128*price {w | f w = true} m := by
  filter_upwards [eventually_ge_atTop 2304,beyond_poly d] with m hm hh
  exact (full_price (f := f) (t := (m+1)^d) hm (fun b => ha m b)).resolve_right hh.not_ge

theorem littleO
    (h : (fun n => (price {w | f w = true} n : ℝ)) =o[atTop] (fun n => (n:ℝ)^2))
    (d : ℕ) : ¬ Relay.Assisted f d := by
  intro ha
  obtain ⟨m,hm⟩ := eventually_atTop.mp (required ha)
  exact Paths.excluded h (a := m) ⟨128,hm⟩


end Locks

end QGCT.Consistency
