module

public import QGCT.Spans.Renewal

/-!
# Growth probability and total charge at one dyadic scale
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def scale (d : ℕ) := (2:ℝ)^d

def load (C : Code n) (R : Finset (BitString n)) := (outside C R).card

def massAt (d : ℕ) (C : Code n) (R : Finset (BitString n)) :=
  (load C R:ℝ) / scale d

def active (d : ℕ) (C : Code n) (R : Finset (BitString n)) :=
  massAt d C R ≤ 1

def rate (d : ℕ) := 1 / (16*scale d)

theorem scale_one (d : ℕ) : 1 ≤ scale d := one_le_pow₀ (by norm_num)

theorem scale_pos (d : ℕ) : 0 < scale d := lt_of_lt_of_le (by norm_num) (scale_one d)

theorem rate_pos (d : ℕ) : 0 ≤ rate d := by unfold rate scale; positivity

theorem four_rate (d : ℕ) : 4*rate d ≤ 1 := by
  have he := scale_pos d
  rw [rate,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [scale_one d]

def slow (d : ℕ) := trial (rate_pos d) (by linarith [four_rate d])

def fast (d : ℕ) := trial (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (rate_pos d)) (four_rate d)

def test (n d : ℕ) := coins (Fin n) (slow d)

def audit (k d : ℕ) (r : Row n) (C : Code n) :=
  (two_draws n (fast d) (slow d)).mean (service k r C)

theorem scaled (d : ℕ) (C : Code n) (R : Finset (BitString n)) :
    (outside C R).card * rate d = massAt d C R / 16 := by unfold rate massAt load; ring

theorem controlled (h : active d C R) : (outside C R).card * rate d ≤ 1/16 := by
  rw [scaled]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem audit_pos (k d : ℕ) (r : Row n) (C : Code n) : 0 ≤ audit k d r C :=
  Law.nonneg _ fun _ => invoice_pos _ _ _ _

theorem audit_bound (p : Model n I)
    (hk : ∀ y i, Room k (p.row i) (extend C (candidate y))) (d : ℕ) : ∑ i, audit k d (p.row i) C ≤ 20*2^k := by
  unfold audit
  rw [← Law.sum _ univ (fun i => service k (p.row i) C)]
  exact Law.le_const _ fun z =>
    invoice_total p (hk z.2) (candidate z.1)

theorem audit_covers (r : Row n) (hk : ∀ y, Room k r (extend C (candidate y))) (h : active d C r.points) :
    (test n d).mean (demand r C) ≤ audit k d r C :=
  renewal r hk (fast d) (slow d) rfl (four_rate d) (controlled h)

theorem growth_rate (h : active d C R) :
    massAt d C R / 32 ≤ (test n d).prob (fun y => ¬ C.Fits R (candidate y)) := by
  let P (i : Fin n) (y : Trial n) := selected C R y = {i}
  let N (y : Trial n) := ¬ C.Fits R (candidate y)
  have hh := (test n d).separate (outside C R) P
    (f := fun y => if N y then 1 else 0) (v := fun _ => 1)
    (fun _ => by split <;> norm_num)
    (fun _ _ _ _ _ hi hj => singleton_inj.mp (hi.symm.trans hj))
    (fun _ _ _ hi => by rw [ite_eq_left (show N _ from one_new hi)])
  have hp (i : Fin n) (hi : i ∈ outside C R) :
      rate d * (3/4) ≤ 1 * (test n d).prob (P i) := by
    unfold test P selected
    rw [one_mul,trace_probability _ (singleton_subset_iff.mpr hi)]
    exact cheap_single (rate_pos d) (by linarith [four_rate d])
      (le_trans (controlled h) (by norm_num))
  refine le_trans ?_ (((sum_le_sum hp).trans hh).trans ?_)
  · rw [sum_const,nsmul_eq_mul,← mul_assoc,scaled]
    have hv : 0 ≤ massAt d C R := by unfold massAt scale; positivity
    linarith
  unfold Law.prob
  apply Law.mono
  intro y
  by_cases hn : C.Fits R (candidate y) <;> simp [N,hn]

end QGCT.Spans
