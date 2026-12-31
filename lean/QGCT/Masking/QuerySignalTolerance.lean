module

public import QGCT.Masking.QuerySignalExample

/-!
# Stability of powered entry windows under arbitrary sparse edits
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

/-- Exponentially sparse edits against arbitrary backgrounds. -/
def EditTolerance (b : ℝ) (M : Magnitude.Tests) :=
  ∀ v : ℝ, b < v → ∀ᶠ n in atTop, ∀ f g,
    (Noise.edits f g:ℝ)*v^n ≤ 2^n → M n f g

theorem EditTolerance.union (h : EditTolerance b M) (k : EditTolerance b N) :
    EditTolerance b (pair M N) := by
  intro v hv
  filter_upwards [h v hv,k v hv] with n hn hu
  exact fun f g he => ⟨hn f g he,hu f g he⟩

theorem absolute_moment (f : BooleanFunction n) (xs : Fin d → BitString n) :
    |moment f xs| ≤ 2^n := by
  apply (abs_sum_le_sum_abs ..).trans
  simp [abs_prod,sign_abs,BitString]

theorem entry_edits (f g : BooleanFunction n) (xs : Fin d → BitString n) (c : ℕ) :
    |moment f xs ^ c - moment g xs ^ c|/(2^n)^c ≤ (2:ℝ)*c*d*Noise.edits f g/2^n := by
  cases c with
  | zero => simp
  | succ c =>
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul_of_nonneg_right ((Oscillation.power_difference
      (absolute_moment f xs) (absolute_moment g xs) c).trans
      (mul_le_mul_of_nonneg_left (Mixed.raw_edits f g xs) (by positivity)))
      (by positivity : 0 ≤ (2:ℝ)^n)).trans
    push_cast
    exact le_of_eq (by ring)

theorem EditTolerance.entries (hb : 0 < b) (hw : Free.Window W) :
    EditTolerance b (Mixed.Reads W b) := by
  obtain ⟨D,hD,hd⟩ := hw
  intro v hv
  filter_upwards [hd,Dense.growth (show PolynomiallyBounded (fun n => 2*D n*D n)
      by fun_prop) hb hv] with n hn hh
  intro f g he d c hc xs
  rcases Nat.eq_zero_or_pos c with rfl|hp
  · rw [pow_zero,pow_zero,sub_self,abs_zero,zero_div]
    positivity
  obtain ⟨hx,hy⟩ := hn d c hc hp
  apply (entry_edits f g xs c).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  push_cast at hh
  calc
    _ = (Noise.edits f g:ℝ)*(2*c*d*b^n) := by ring
    _ ≤ (Noise.edits f g:ℝ)*(2*D n*D n*b^n) := by gcongr
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity)).trans he

theorem EditTolerance.compatible (hb : 0 < b) (he : b < 2) (hw : Free.Window W)
    (ht : Mixed.Tolerates W b M) : EditTolerance b M := by
  intro v hv
  obtain ⟨a,ha,ha'⟩ := exists_between hv
  filter_upwards [ht a ha,EditTolerance.entries (hb.trans ha) hw v ha'] with n hn hu
  intro f g hh
  apply hn f g _ (hu f g hh)
  rintro d ⟨c,_,hp,hl⟩
  exact ((Free.low_power hb he hp).not_ge hl).elim

end Coherent.Quotients.Fusion

end QGCT.Masking
