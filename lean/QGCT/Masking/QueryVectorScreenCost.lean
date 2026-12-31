module

public import QGCT.Masking.QueryVectorScreen

/-!
# Recovery of both shared costs from the reduced tests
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

variable {D : ℕ → ℕ}

def Criterion (A W : ℕ → ℕ) (k : ℕ) (v b : ℝ) :=
  2≤v*b ∨ 4≤k ∨ FullOn A W ∧ (0<k ∨ Capacity A W v b)

theorem Criterion.capacity (h : Criterion A W 0 v b) (hA : Base A) (hv : 0<v)
    (hb : 0<b) : Capacity A W v b := by
  rcases h with hr|hk|⟨_,hk|hc⟩
  · apply (hA.poly (show PolynomiallyBounded (fun _ => 2) by fun_prop)).weaken
    filter_upwards with n
    apply (min_le_right ..).trans
    have hh : rowBudget v b n≤1 := by
      apply Nat.floor_le_of_le
      rw [Nat.cast_one]
      exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hr)
    simpa using Nat.pow_le_pow_right (by decide : 0<2) hh
  · omega
  · omega
  exact hc

variable {π : Mode} {X Y : Sequences W}

theorem Counted.surveyed (hg : Counted A Y) (hA : Base A) (hv : 1<v) (hb : 1<b)
    (hc : Criterion A W k v b) (h : ∀ᶠ n in atTop, Survey k v b (X n) (Y n)) :
    Counted A X := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have hh := (hA.sum hg (hA.poly (show PolynomiallyBounded (fun _ => 1) by fun_prop))).mult
      (hA.apply (hc.capacity hA (zero_lt_one.trans hv) (zero_lt_one.trans hb))
        (show PolynomiallyBounded (fun n => n^2*2) by fun_prop))
    apply hh.weaken
    filter_upwards [h,Dense.growth (show PolynomiallyBounded (fun _ => 8) by fun_prop)
      zero_lt_one hv,Dense.growth (show PolynomiallyBounded (fun _ => 2) by fun_prop)
      zero_lt_one hb] with n hn hx he
    norm_num at hx he
    exact hn.coordinate_bound (zero_lt_one.trans hv) (zero_lt_one.trans hb)
      hx (one_div_le_one_div_of_le (by norm_num) he)
  apply Fits.weaken hg
  filter_upwards [h] with n hn
  have hh := output_count (X n) (Y n)
  rw [hn.rows hk,pow_zero,mul_one] at hh
  exact hh

theorem Counted.lines (h : Counted A X) (π : Mode)
    (he : ∀ i : Pick W, Fits A (fun n => π.scalar (line (X n) (i n)))) : π.Small A X := by
  choose i hi using fun n => π.worst (X n)
  exact (Fits.mult h (he i)).weaken (Eventually.of_forall hi)

theorem Mode.Small.lines (h : π.Small A X) (hA : Base A) (i : Pick W) :
    Fits A (fun n => π.scalar (line (X n) (i n))) :=
  (hA.sum h (hA.poly (show PolynomiallyBounded (fun _ => 1) by fun_prop))).weaken
    (Eventually.of_forall fun n => π.line_le (X n) (i n))

theorem Mode.screened (π : Mode) (hA : Base A) (hα : 0<α) (hl : α<1) (hv : 1<v)
    (hb : (2:ℝ)^α≤b) (hc : Coverage A D) (hd : ∀ᶠ n in atTop, 2*D n≤n+1)
    (hh : Criterion A W k v b) : π.Screened A W α k v b D := by
  intro F G he
  have hb' := (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hα).trans_le hb
  have hf (h : π.Small A G) := (h.counted hA).surveyed hA hv hb' hh (he.mono fun _ hn => hn.2.left)
  have hg (h : π.Small A F) := (h.counted hA).surveyed hA hv hb' hh (he.mono fun _ hn => hn.2.right)
  by_cases hr : 2≤v*b ∨ 4≤k
  · have hs (i : Pick W) : Fits A (fun n => π.scalar (line (F n) (i n))) ↔
        Fits A (fun n => π.scalar (line (G n) (i n))) := by
      apply π.two hA hα hl hv hb hr hc hd
      filter_upwards [he] with n hn
      exact ⟨hn.1.pick (within hl.le n) _,hn.2.line (zero_lt_one.trans hb') _⟩
    exact ⟨fun h => (hg h).lines π (fun i => (hs i).mp (h.lines hA i)),
      fun h => (hf h).lines π (fun i => (hs i).mpr (h.lines hA i))⟩
  rw [Criterion] at hh
  have ht : FullOn A W := by tauto
  exact ⟨fun h => (hg h).sufficient hA ht π,fun h => (hf h).sufficient hA ht π⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
