module

public import QGCT.Masking.QueryCycleSparse
public import QGCT.Masking.EvenTransfer

/-!
# A single even tensor with every sign forgotten

Equality of absolute entries at one even order controls exact
circuit size and maximum submodular price. The comparison uses the
square tensor and pays for a second independent translation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity Filter
open scoped Classical

namespace Coherent.Magnitude

open Cycles

variable {n m k t B : ℕ} {f g : BooleanFunction n}

def Same (f g : BooleanFunction n) (d : ℕ) :=
  ∀ xs : Fin d → BitString n, |moment f xs| = |moment g xs|

theorem Same.symm (h : Same f g m) : Same g f m := fun xs => (h xs).symm

theorem Same.lower (h : Same f g (2*k)) (ht : t ≤ k) : Same f g (2*t) := by
  intro xs
  have he (d : ℕ) (hd : d = 2*k) (ys : Fin d → BitString n) :
      |(zmoment f ys:ℝ)| = |(zmoment g ys:ℝ)| := by
    subst d
    rw [zmoment_cast,zmoment_cast,h]
  rw [← zmoment_cast,← zmoment_cast,← zmoment_extend f xs (k-t),← zmoment_extend g xs (k-t)]
  exact he _ (by omega) _

theorem Same.energy (h : Same f g (2*k)) (u : BooleanFunction n) (z : Fin m → BitString n) :
    Cycles.energy 2 k u z f = Cycles.energy 2 k u z g := by
  rw [energy_eq,energy_eq]
  apply congrArg (contract k u z)
  funext xs
  rw [← sq_abs,h,sq_abs]

theorem Same.blocks {F : Finset (BooleanFunction n)} (h : Same f g (2*k)) (hg : g ∈ F) :
    ¬ Wins F f 2 k 1 m := by
  rintro ⟨a,z,hz⟩
  have hh := hz g hg
  rw [Nat.cast_one,one_mul,← h.energy] at hh
  exact hh.not_ge (energy_self a f z)

theorem room (h : Resolves n B k) : 1 * 2^(n*2) ≤ (B^2)^(2*k) := by
  rw [one_mul,pow_mul,← pow_mul B,mul_comm 2 (2*k),pow_mul B]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans h) _

theorem Same.bounds (h : Same f g (2*k)) (hB : 0 < B) (hr : Resolves n B k) :
    size f ≤ paid n 2 (B^2) (size g) ∧ batchSize f ≤ paid n 2 (B^2) (batchSize g) := by
  have hp : 0 < B^2 := by positivity
  constructor
  · exact le_of_not_gt fun hh => h.blocks ((Table.in_circuits g).mpr le_rfl)
      (gate_probe hp (by decide) hr.pos (by decide) (room hr) hh)
  exact le_of_not_gt fun hh => h.blocks ((Table.in_prices g).mpr (Nat.le_ceil _))
    (price_probe hp (by decide) hr.pos (by decide) (room hr) hh)

variable {r : ℕ → ℕ} {x y : Tables}

theorem transfer (hr : Scale r) (h : ∀ᶠ n in atTop, Same (x n) (y n) (2*r n)) :
    (PolynomiallyBounded (fun n => size (x n)) ↔ PolynomiallyBounded (fun n => size (y n))) ∧
    (PolynomiallyBounded (fun n => batchSize (x n)) ↔ PolynomiallyBounded (fun n => batchSize (y n))) := by
  obtain ⟨d,hd⟩ := hr.resolves_even
  have hh (z : ℕ → ℕ) (hz : PolynomiallyBounded z) :
      PolynomiallyBounded (fun n => paid n 2 ((n^d)^2) (z n)) :=
    paid_poly (c := fun _ => 2) (B := fun n => (n^d)^2) (by fun_prop) (by fun_prop) hz
  refine ⟨⟨fun hx => (hh _ hx).mono ?_,fun hy => (hh _ hy).mono ?_⟩,
    ⟨fun hx => (hh _ hx).mono ?_,fun hy => (hh _ hy).mono ?_⟩⟩
  all_goals filter_upwards [hd,h,eventually_ge_atTop 1] with n hn he hn'
  · exact (he.symm.bounds (pow_pos hn' _) hn).1
  · exact (he.bounds (pow_pos hn' _) hn).1
  · exact (he.symm.bounds (pow_pos hn' _) hn).2
  exact (he.bounds (pow_pos hn' _) hn).2

end Coherent.Magnitude

end QGCT.Masking
