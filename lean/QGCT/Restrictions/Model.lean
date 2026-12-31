module

public import QGCT.Restrictions.Payment

/-!
# Normalizing the payment by the worst binary escape probability
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

variable {L : ℕ} {B : ℝ}

def line (μ : Law (Sample n r k)) (hB : 0 < B) (a : Sample n r k) :=
  row a (μ.wt a/B) (div_nonneg (μ.pos a) hB.le)

theorem charge_sum (μ : Law (Sample n r k)) (hB : 0 < B) (T : Pool n) (f : BooleanFunction n) :
    ∑ a, (line μ hB a).charge T f = μ.prob (fun a => fresh a T f) / B := by
  rw [Law.prob,Law.mean,Finset.sum_div]
  apply sum_congr rfl
  intro a _
  by_cases h : fresh a T f <;> simp [line,charge_row,h]

namespace Schedule

variable (S : Schedule r L)

def model (n k : ℕ) (hB : 0 < B) (hc : chargeCap r k L ≤ B) : Model n (Sample n r k) where
  row := line (S.tests n k) hB
  step T o v hv := by
    obtain ⟨f,g,he⟩ := binary_escape (r := r) (k := k) o v T hv
    rw [charge_sum,div_le_one hB]
    exact ((S.tests n k).pr_le he).trans ((S.escape f g k).trans hc)

theorem bill (hn : S.Fast n) (hB : 0 < B) (hc : chargeCap r k L ≤ B) :
    (1 - missCap r k L)/B ≤
      (S.model n k hB hc).total univ (inputs n) (Cslib.parity n) := by
  simp only [Model.total,model,charge_sum]
  have he (a : Sample n r k) :
      fresh a (inputs n) (Cslib.parity n) ↔ ¬ ordinary a (Cslib.parity n) := by
    simp [fresh,initial]
  rw [Law.pr_congr _ he,Law.pr_not]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (S.parity_ordinary hn k) _) hB.le

end Schedule

def cap (k : ℕ) := 64*(Real.exp 3+9) * k^2 / 4^k

theorem cap_pos (hk : 0 < k) : 0 < cap k := by unfold cap; positivity

theorem cap_bound (k : ℕ) : chargeCap (4*k) k (16^k) ≤ cap k := by
  unfold chargeCap cap
  push_cast
  have hh : (k:ℝ)^2 * (9/16^k) ≤ 9/4^k := by
    refine (mul_le_mul_of_nonneg_right (square_le k) (by positivity : (0:ℝ) ≤ 9/16^k)).trans ?_
    rw [show (16:ℝ)^k = (4^k)^2 by rw [← pow_mul,mul_comm k,pow_mul]; norm_num]
    apply le_of_eq
    field_simp
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end QGCT.Restrictions
