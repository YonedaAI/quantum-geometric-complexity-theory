module

public import QGCT.Masking.SubsetTradeoff
public import QGCT.Masking.PositionTests

/-!
# How many polynomial-size position pools are necessary?

Even with complete joint profiles and no order limit, any fixed menu
preserving either resource must have log-cardinality at least a
constant times n²/log n if each individual pool has polynomial size.
The same lower bound applies to completeness of supported tests.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Positions

def PolynomialWidth (P : Pools) : Prop :=
  PolynomiallyBounded fun n => (P n).sup Finset.card

def CountScale (a : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ n in atTop, n^2 ≤ C * a n * digits n

def CountBound (a : ℕ → ℕ) (P : Pools) : Prop :=
  ∃ A : ℕ, ∀ᶠ n in atTop, (P n).card ≤ 2^(A*a n)

variable {a : ℕ → ℕ} {P : Pools}

theorem PolynomialWidth.deficit_bound (hp : PolynomialWidth P) :
    ∀ᶠ n in atTop, n ≤ 2*deficit (P n) := by
  obtain ⟨d,hd⟩ := hp
  filter_upwards [hd,digits_growth (2*d)] with n hn he
  have hh : Nat.clog 2 ((P n).sup Finset.card) ≤ d*digits n := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [Nat.mul_comm d,pow_mul]
    exact hn.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le d)
  rw [Nat.mul_assoc] at he
  unfold deficit
  omega

theorem polynomial_count (hp : PolynomialWidth P) (hs : PreservesSize P ∨ PreservesPrice P) :
    CountScale (fun n => familyBits (P n)) := by
  obtain ⟨C,hC⟩ := necessary_scale hs
  refine ⟨32*C,?_⟩
  filter_upwards [hp.deficit_bound,hC,digits_growth (48*C)] with n hn hm he
  change deficit (P n)^2 ≤ (4*familyBits (P n)+6*n)*(digits n*C) at hm
  have hh := Nat.pow_le_pow_left hn 2
  have hf := Nat.mul_le_mul_right n he
  nlinarith only [hh,hm,hf]

theorem complete_count (hp : PolynomialWidth P) (hs : CompleteSize P ∨ CompletePrice P) :
    CountScale (fun n => familyBits (P n)) :=
  polynomial_count hp (hs.imp CompleteSize.preserves CompletePrice.preserves)

theorem CountBound.required (ha : CountBound a P) (hp : PolynomialWidth P)
    (hs : PreservesSize P ∨ PreservesPrice P) : CountScale a := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨C,hC⟩ := polynomial_count hp hs
  refine ⟨C*A,?_⟩
  filter_upwards [hA,hC] with n hn hm
  have he : familyBits (P n) ≤ A*a n := (Nat.clog_le_iff_le_pow (by decide)).mpr hn
  rw [mul_assoc C A]
  exact hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))

theorem too_few (hp : PolynomialWidth P)
    (hs : ∀ C : ℕ, ∀ᶠ n in atTop, C * familyBits (P n) * digits n < n^2) :
    SmallPools P := by
  intro C
  filter_upwards [hp.deficit_bound,hs (32*C),digits_growth (48*C)] with n hn hm he
  change (4*familyBits (P n)+6*n)*(digits n*C) < deficit (P n)^2
  have hh := Nat.pow_le_pow_left hn 2
  have hf := Nat.mul_le_mul_right n he
  nlinarith only [hh,hm,hf]

end Positions

end QGCT.Masking
