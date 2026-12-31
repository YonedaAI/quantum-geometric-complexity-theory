module

public import QGCT.Masking.QueryVectorMissing

/-!
# The counts of coordinates suffice once the truth tables fit the active widths
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {π : Mode} {X Y : Sequences W}

def Counted (A : ℕ → ℕ) (X : Sequences W) :=
  Fits A (fun n => (coordinates (X n)).ncard)

theorem Mode.Small.counted (h : π.Small A X) (hA : Base A) : Counted A X := by
  apply (hA.sum (hA.poly (show PolynomiallyBounded id by fun_prop)) h).weaken
  exact Eventually.of_forall fun n => π.count _

theorem Counted.sufficient (hh : Counted A X) (hA : Base A)
    (ht : FullOn A W) (π : Mode) : π.Small A X := by
  have he := hA.sum (hA.poly (show PolynomiallyBounded id by fun_prop)) ht
  apply (Fits.mult hh (hA.apply he (tableBound_poly 1))).weaken
  filter_upwards with n
  apply π.upper
  rintro f ⟨i,rfl⟩
  apply (π.scalar_le _).trans
  rw [ite_eq_right (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))]
  apply truth_table (Nat.le_add_right ..)
  unfold ceiling
  rw [pow_one]
  exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem Counted.exact (hg : Counted A Y) (hk : 0<k)
    (h : ∀ᶠ n in atTop, Views k v b u a (X n) (Y n)) : Counted A X := by
  apply Fits.weaken hg
  filter_upwards [h] with n hn
  have hh := output_count (X n) (Y n)
  rw [(Comparison.synchronous hn).rows hk,card_empty,pow_zero,mul_one] at hh
  exact hh

theorem Counted.approximate (hg : Counted A Y) (hA : Base A)
    (hv : 1<v) (hb : 1<b) (hr : v*b≤2) (hc : Capacity A W v b)
    (h : ∀ᶠ n in atTop, Views k v b u a (X n) (Y n)) : Counted A X := by
  have hh := (hA.sum hg (hA.poly (show PolynomiallyBounded (fun _ => 1) by fun_prop))).mult
    (hA.apply hc (show PolynomiallyBounded (fun n => n^4) by fun_prop))
  apply hh.weaken
  filter_upwards [h,Dense.growth (show PolynomiallyBounded (fun _ => 8) by fun_prop)
    zero_lt_one hv,Dense.growth (show PolynomiallyBounded (fun _ => 2) by fun_prop)
    zero_lt_one hb] with n hn hx he
  norm_num at hx he
  exact Comparison.coordinate_bound hn (zero_lt_one.trans hv) (zero_lt_one.trans hb)
    hr hx (one_div_le_one_div_of_le (by norm_num) he)

theorem Mode.enough (π : Mode) (hA : Base A) (hv : 1<v) (hb : 1<b) (hr : v*b≤2)
    (ht : FullOn A W) (hc : 0<k ∨ Capacity A W v b) : π.Retained A W α k v b u a := by
  have hh (F G : Sequences W) (h : ∀ᶠ n in atTop, Views k v b u a (F n) (G n))
      (hg : π.Small A G) : π.Small A F := by
    apply Counted.sufficient _ hA ht
    rcases hc with hk|hc
    · exact (hg.counted hA).exact hk h
    exact (hg.counted hA).approximate hA hv hb hr hc h
  intro F G he
  exact ⟨hh G F (he.mono fun _ hn => Comparison.symm hn.2),hh F G (he.mono fun _ hn => hn.2)⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
