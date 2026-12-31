module

public import QGCT.Consistency.Projection

/-!
# A near-linear length for eliminating polynomially many queries

The pin count is logarithmic in the unpadded input length. For all
sufficiently large lengths the resulting whole-input gate bound
uses exactly three extra gates beyond the preprocessing circuit.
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

namespace Master

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter

def count (d m : ℕ) := (5+2*m.size)*(d*2)+7

def span (d m : ℕ) := length m (count d m)

theorem eventually_count (d : ℕ) :
    ∀ᶠ m in atTop, count d m ≤ m := by
  have hp : PolynomiallyBounded (fun n => (5+2*(n+1))*(d*2)+7) := by fun_prop
  obtain ⟨a,ha⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^a)] with m hm
  have hs : a < m.size := Nat.lt_size.mpr hm
  have he := (ha (m.size-1) (by omega)).trans_le (Nat.lt_size.mp (by omega : m.size-1 < m.size))
  simpa only [count,Nat.sub_add_cancel (show 1 ≤ m.size by omega)] using he.le

theorem span_bound (h : count d m ≤ m) : span d m + 1 ≤ 20*(m+1)^2 := by
  have h₁ : span d m ≤ Relay.width m :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  exact (Nat.add_le_add_right h₁ 1).trans (Relay.bound m).2

theorem span_poly (d : ℕ) : PolynomiallyBounded (span d) := by
  apply PolynomiallyBounded.mono (g := fun n => 20*(n+1)^2) (by fun_prop)
  filter_upwards [eventually_count d] with m hm
  exact (Nat.le_succ _).trans (span_bound hm)

theorem margin (h : count d m ≤ m) : 72*((span d m + 1)^d)^2 < 2^(count d m) := by
  have hu : span d m+1 ≤ 2^(5+2*m.size) := by
    have hs : m+1 ≤ 2^m.size := Nat.size_le.mp le_rfl
    rw [pow_add,mul_comm 2 m.size,pow_mul]
    exact (span_bound h).trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hs _))
  calc
    _ < 2^7 * ((span d m+1)^d)^2 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ 2^7 * ((2^(5+2*m.size))^d)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hu _) _)
    _ = 2^(count d m) := by rw [count,mul_comm (2^7),← pow_mul,← pow_mul,← pow_add]

theorem restrictions (ha : Relay.Assisted f d) :
    ∀ᶠ m in atTop, ∃ e, ∃ E : Finset (BitString (count d m)),
      E.card ≤ 36*((span d m+1)^d)^2 ∧ ∀ u ∉ E, Recovers f m u e := by
  filter_upwards [eventually_count d,eventually_ge_atTop 2] with m h hm
  obtain ⟨e,_,E,hE,hg⟩ := many hm (h.trans Nat.lt_two_pow_self.le)
    (f := f) (fun b => ha _ b) (margin h)
  exact ⟨e,E,hE,hg⟩

theorem gate_transfer (ha : Relay.Assisted f d) :
    ∀ᶠ m in atTop, Centered.excess Prefix.sat.language m ≤
      Centered.excess (language f) (span d m) + 3 := by
  filter_upwards [eventually_count d,eventually_ge_atTop 2] with m h hm
  rw [Centered.excess_eq,Centered.excess_eq]
  exact gates hm (h.trans Nat.lt_two_pow_self.le) (fun b => ha _ b) (margin h)


end Master

end Locks

end QGCT.Consistency
