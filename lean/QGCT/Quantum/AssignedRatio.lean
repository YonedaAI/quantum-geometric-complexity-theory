module

public import QGCT.Quantum.AssignedBound

/-!
# An explicit square-root correction in the number of vertices

Choosing the test size of order √m gives a bound on all matrix lengths
with error of order m^(3/2). The resulting leading coefficient 27/13
is a lower bound on the number of gates per input bit.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

private theorem assigned_arithmetic {M s : ℕ} (hk : 3 ≤ k)
    (h₁ : 5*k ≤ s) (h₂ : s+1 ≤ 5*(k+1)) (hm : 1 ≤ m)
    (hs : m ≤ (s+1)*(s+1))
    (h : (54*k+22)*(m*m) ≤ (26*k+32)*M +
      (1000*k*k + 1106*k + 288)*m + (56*k+48)) :
    27*(m*m) ≤ 13*M + 212*m*(s+2) := by
  have he : m ≤ 5*(k+1)*(s+2) := hs.trans (Nat.mul_le_mul h₂ (by omega))
  have hc : 578*m + 13*((1000*k*k + 1106*k + 288) + (56*k+48)) ≤
      (26*k+32)*212*(s+2) := by
    have hu := Nat.mul_le_mul_left (2622*k+3894) (show 5*k+2 ≤ s+2 by omega)
    linarith only [he,hu,hk,Nat.mul_le_mul_right k hk]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 26*k+32 by omega)
  linarith only [h,Nat.mul_le_mul_right m hc,Nat.mul_le_mul_left (56*k+48) hm]

theorem hamiltonian_assigned_finite (m : ℕ) :
    27*(m*m) ≤ 13*complexity interpretation (single (directedHamiltonian m)) +
      212*m*(m.sqrt+2) := by
  let s := m.sqrt
  let k := s/5
  have h₁ : 5*k ≤ s := by unfold k; omega
  have h₂ : s+1 ≤ 5*(k+1) := by unfold k; omega
  have hs : m ≤ (s+1)*(s+1) := (Nat.lt_succ_sqrt m).le
  by_cases hl : 15 ≤ s
  · have hm : 14*k+24 < m := by
      have hm' : 15*s ≤ m := (Nat.mul_le_mul_right s hl).trans (Nat.sqrt_le m)
      omega
    have hk : 3 ≤ k := by omega
    exact assigned_arithmetic hk h₁ h₂ (by omega) hs (hamiltonian_assigned_complexity (by omega) hm)
  by_cases hm : 4 ≤ m
  · have h := hamiltonian_complexity hm
    have he : m*(m-1) + m = m*m := by
      rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
    have hu : m ≤ 15*(s+1) := hs.trans (Nat.mul_le_mul_right _ (by omega))
    change 27*(m*m) ≤ _ + 212*m*(s+2)
    linarith only [h,he,Nat.mul_le_mul_right m hu,hm,Nat.zero_le (m*s)]
  have hu := Nat.mul_le_mul_right m (show m ≤ 4 by omega)
  linarith only [hu,Nat.zero_le m,Nat.zero_le (m*m.sqrt),
    Nat.zero_le (complexity interpretation (single (directedHamiltonian m)))]

theorem hamiltonian_assigned_size (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    27*(m*m) ≤ 13*C.size + 212*m*(m.sqrt+2) :=
  (hamiltonian_assigned_finite m).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (complexity_le_of_computes C hc)) _)

/-- A concrete coefficient with no additive error. -/
theorem hamiltonian_two_point_zero_seven (hm : 5480000 ≤ m) :
    207*(m*m) ≤ 100*complexity interpretation (single (directedHamiltonian m)) := by
  have h := hamiltonian_assigned_complexity (m := m) (k := 492) (by decide) (by omega)
  have hm' := Nat.mul_le_mul_right m hm
  omega

theorem hamiltonian_assigned_ratio (r : ℝ) (hr : r < 27/13) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ) / (m:ℝ)^2 := by
  have hpos : 0 < 27-13*r := by linarith
  obtain ⟨l,hl⟩ := exists_nat_gt (636/(27-13*r))
  let a := l+1
  have ha : 1 ≤ a := Nat.succ_pos _
  have he : 636/(27-13*r) < (a:ℝ) := hl.trans_le (by exact_mod_cast Nat.le_succ l)
  filter_upwards [eventually_ge_atTop (a*a)] with m hm
  have hs : a ≤ m.sqrt := Nat.le_sqrt.mpr hm
  have hmpos : 0 < (m:ℝ) := by
    exact_mod_cast (Nat.mul_pos ha ha).trans_le hm
  have hu : (a:ℝ)*m.sqrt ≤ m := by
    exact_mod_cast (Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le m)
  have hb : 1 ≤ (m.sqrt:ℝ) := by exact_mod_cast ha.trans hs
  have hbudget : 212*((m.sqrt:ℝ)+2) ≤ (27-13*r)*m := by
    linarith only [hb,mul_le_mul_of_nonneg_right ((div_lt_iff₀ hpos).mp he).le
      (show 0 ≤ (m.sqrt:ℝ) by positivity),mul_le_mul_of_nonneg_left hu hpos.le]
  have hmain : 27*((m:ℝ)*m) ≤
      13*(complexity interpretation (single (directedHamiltonian m)) : ℝ) +
        212*m*((m.sqrt:ℝ)+2) := by exact_mod_cast hamiltonian_assigned_finite m
  apply (le_div_iff₀ (sq_pos_of_pos hmpos)).mpr
  linarith only [hmain,mul_le_mul_of_nonneg_right hbudget hmpos.le]

end QGCT.Quantum
