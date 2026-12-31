module

public import QGCT.Masking.QueryQuotientRate

/-!
# Sharp thresholds for otherwise arbitrary competitors of a quotient tree

The structural promise is placed only on the reference table.
Polynomial gate size and polynomial singleton price each give the
same exact criterion, including both geometric endpoints.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

open QGCT.Voting

variable {P S : ℕ → ℕ} {U : ℕ → Set ℕ} {L : Tests N}

variable {α b : ℝ}

def Adequate (U : ℕ → Set ℕ) (α : ℝ) (c : ℕ) (b : ℝ) :=
  Magnitude.Enough U ∧ 2 ≤ b ∧ rate α c ≤ b^2

theorem adequate (hc : 0 < c) (ha : 0 < α) (hl : α ≤ 1) (h : Adequate U α c b) (r : ℕ) :
    Both (width α) id r (observation id U c b) := by
  obtain ⟨hu,hb,hc'⟩ := h
  have hb' : 0 < b := by linarith
  apply sufficient (A := 1) hc hu (by fun_prop) (linear_width hl) (wide ha) (within hl)
  refine Eventually.of_forall fun j => ⟨by positivity,?_,?_⟩
  · rw [id_eq,one_div,inv_mul_eq_div]
    exact lt_of_le_of_lt ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hb j)) (by norm_num)
  rw [id_eq,one_div,inv_pow,inv_mul_eq_div,div_le_one (by positivity)]
  apply (rate_bounds ha c j).1.trans
  rw [← pow_mul b,mul_comm j,pow_mul b]
  exact pow_le_pow_left₀ (by unfold rate; positivity) hc' _

theorem required (hc : 0 < c) (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b)
    (hu : Cycles.Envelope U) (h : Keeps (width α) id r (observation id U c b)) :
    Adequate U α c b :=
  ⟨(necessary h hc (by fun_prop) (wide ha) (within hl) hu
    (Eventually.of_forall fun _ => by positivity)).1,
    ambient_rate h hc hb (by fun_prop) (wide ha) (within hl) hu,quotient_rate h hc ha hl hb hu⟩

theorem classify (hc : 0 < c) (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b)
    (hu : Cycles.Envelope U) (r : ℕ) :
    let data := observation id U c b
    let ok := Magnitude.Enough U ∧ 2 ≤ b ∧ ((2:ℝ)^α)^(c+1) ≤ b^2
    (Preserves size (width α) id r data ↔ ok) ∧ (Preserves batchSize (width α) id r data ↔ ok) :=
  ⟨⟨fun h => required hc ha hl hb hu (.inl h),fun h => (adequate hc ha hl h r).1⟩,
    ⟨fun h => required hc ha hl hb hu (.inr h),fun h => (adequate hc ha hl h r).2⟩⟩

theorem rates_iff (hc : 0 < c) (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b)
    (hu : Cycles.Envelope U) (r : ℕ) :
    Keeps (width α) id r (observation id U c b) ↔
      Both (width α) id r (observation id U c b) :=
  ⟨fun h => adequate hc ha hl (required hc ha hl hb hu h) r,fun h => .inl h.1⟩

end Coherent.Quotients

end QGCT.Masking
