module

public import QGCT.Masking.QueryVectorClassification

/-!
# Two families of even tensors suffice for the scalar step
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

def shortCopies (k : ℕ) (v : ℝ) (n : ℕ) :=
  if 4≤k then 1 else peak (fun n => v^n) 1 n

def shortTolerance (k : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  if 4≤k then 0 else 1/b^n

def two (k : ℕ) (v b : ℝ) (D : ℕ → ℕ) : Magnitude.Tests :=
  fun n f g => Near f g (shortCopies k v n) 4 (shortTolerance k b n) ∧
    Near f g 1 (4*D n) (1/b^n)

def shortWindow (k : ℕ) (v : ℝ) : Mixed.Schedule := fun n d =>
  {c | d=4 ∧ c=shortCopies k v n}

theorem short_allowance (hv : 0<v) (hb : 0<b) (hh : 2≤v*b ∨ 4≤k)
    (hx : (thresholdFee 1:ℝ)≤v^n) (he : 1/b^n≤1/2) :
    allowance (shortWindow k v) (commonGauge (shortTolerance k b)) 1 n ≤
      4*thresholdFee 1*(1+1) := by
  by_cases hk : 4≤k
  · have hw : Present (shortWindow k v) 1 n :=
      ⟨2,le_rfl,0,rfl,by simp [shortCopies,hk]⟩
    apply (allowance_raw (e:=shortTolerance k b)
      (by simp [shortTolerance,hk]) hw).trans
    simp [rawAllowance,shortTolerance,hk]
  have hw : shortWindow k v = spike (fun n => v^n) 1 := by
    funext n d
    ext c
    simp [shortWindow,shortCopies,spike,hk]
  rw [hw,show shortTolerance k b = (fun n => 1/b^n) by funext; simp [shortTolerance,hk]]
  apply (peak_allowance (by positivity : 0≤1/b^n) 1).trans
  apply (power_allowance hx (by positivity) he).trans
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (small_raw hv hb (hh.resolve_right hk) n) _)

theorem Mode.two (π : Mode) (hA : Base A) (hα : 0<α) (hl : α<1) (hv : 1<v)
    (hb : (2:ℝ)^α≤b) (hh : 2≤v*b ∨ 4≤k) (hc : Coverage A D)
    (hd : ∀ᶠ n in atTop, 2*D n ≤ n+1) : Retains π.scalar α A 1 (Parallel.two k v b D) := by
  have h' : Sight α 1 (Parallel.two k v b D) D := by
    filter_upwards [hd,exponential_precision hα hb] with n hn he
    exact ⟨hn,fun _ _ _ h => ⟨_,he.2,h.2⟩⟩
  let W := shortWindow k v
  let E := commonGauge (shortTolerance k b)
  have hs : Stronger (Parallel.two k v b D) (Mixed.pair (ReadsAt W E) (Parallel.two k v b D)) := by
    filter_upwards with n
    intro f g h
    refine ⟨?_,h⟩
    rintro d c ⟨rfl,rfl⟩
    exact h.1
  have hp := (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hα).trans_le hb
  have hw : Fits A (allowance W E 1) := by
    apply (hA.poly (show PolynomiallyBounded (fun _ => 4*thresholdFee 1*(1+1)) by fun_prop)).weaken
    filter_upwards [(paid_exponential hv hA 1).1,Dense.growth
      (show PolynomiallyBounded (fun _ => 2) by fun_prop) zero_lt_one hp] with n hn he
    norm_num at he
    exact short_allowance (zero_lt_one.trans hv) (zero_lt_one.trans hp) hh hn
      (one_div_le_one_div_of_le (by norm_num) he)
  apply hs.retains
  apply (h'.transfer hα hl W E).retains hA (hA.sum hw ((fits_bits hA).mpr hc))
  cases π with
  | gates => exact Or.inl Mode.gates_scalar
  | prices => exact Or.inr Mode.prices_scalar

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
