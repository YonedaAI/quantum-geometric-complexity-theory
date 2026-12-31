module

public import QGCT.Quantum.ForwardBound

/-!
# An explicit square-root correction in the number of vertices

Choosing the test size of order √m gives a bound on all matrix lengths
with error of order m^(3/2). The resulting leading coefficient 43/21
is a lower bound on the number of gates per input bit.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

private theorem forward_arithmetic {M s : ℕ} (hk : 3 ≤ k)
    (h₁ : 5*k ≤ s) (h₂ : s+1 ≤ 5*(k+1)) (hm : 1 ≤ m)
    (hs : m ≤ (s+1)*(s+1))
    (h : (86*k+38)*(m*m) ≤ (42*k+40)*M +
      (1224*k*k + 1602*k + 480)*m + (88*k+80)) :
    43*(m*m) ≤ 21*M + 235*m*(s+2) := by
  have he : m ≤ 5*(k+1)*(s+2) := hs.trans (Nat.mul_le_mul h₂ (by omega))
  have hc : 922*m + 21*((1224*k*k + 1602*k + 480) + (88*k+80)) ≤
      (42*k+40)*235*(s+2) := by
    have hu := Nat.mul_le_mul_left (5260*k+4790) (show 5*k+2 ≤ s+2 by omega)
    linarith only [he,hu,hk,Nat.mul_le_mul_right k hk]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 42*k+40 by omega)
  linarith only [h,Nat.mul_le_mul_right m hc,Nat.mul_le_mul_left (88*k+80) hm]

theorem hamiltonian_forward_finite (m : ℕ) :
    43*(m*m) ≤ 21*complexity interpretation (single (directedHamiltonian m)) +
      235*m*(m.sqrt+2) := by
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
    exact forward_arithmetic hk h₁ h₂ (by omega) hs (hamiltonian_forward_complexity (by omega) hm)
  by_cases hm : 4 ≤ m
  · have h := hamiltonian_complexity hm
    have he : m*(m-1) + m = m*m := by
      rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
    have hu : m ≤ 15*(s+1) := hs.trans (Nat.mul_le_mul_right _ (by omega))
    change 43*(m*m) ≤ _ + 235*m*(s+2)
    linarith only [h,he,Nat.mul_le_mul_right m hu,hm,Nat.zero_le (m*s)]
  have hu := Nat.mul_le_mul_right m (show m ≤ 4 by omega)
  linarith only [hu,Nat.zero_le m,Nat.zero_le (m*m.sqrt),
    Nat.zero_le (complexity interpretation (single (directedHamiltonian m)))]

theorem hamiltonian_forward_size (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    43*(m*m) ≤ 21*C.size + 235*m*(m.sqrt+2) :=
  (hamiltonian_forward_finite m).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (complexity_le_of_computes C hc)) _)

/-- A concrete coefficient with no additive error. -/
theorem hamiltonian_two_point_zero_four (hm : 2100000 ≤ m) :
    51*(m*m) ≤ 25*complexity interpretation (single (directedHamiltonian m)) := by
  have h := hamiltonian_forward_complexity (m := m) (k := 273) (by decide) (by omega)
  have hm' := Nat.mul_le_mul_right m hm
  omega

theorem hamiltonian_forward_ratio (r : ℝ) (hr : r < 43/21) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ) / (m:ℝ)^2 := by
  have hpos : 0 < 43-21*r := by linarith
  obtain ⟨l,hl⟩ := exists_nat_gt (705/(43-21*r))
  let a := l+1
  have ha : 1 ≤ a := Nat.succ_pos _
  have he : 705/(43-21*r) < (a:ℝ) := hl.trans_le (by exact_mod_cast Nat.le_succ l)
  filter_upwards [eventually_ge_atTop (a*a)] with m hm
  have hs : a ≤ m.sqrt := Nat.le_sqrt.mpr hm
  have hmpos : 0 < (m:ℝ) := by
    exact_mod_cast (Nat.mul_pos ha ha).trans_le hm
  have hu : (a:ℝ)*m.sqrt ≤ m := by
    exact_mod_cast (Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le m)
  have hb : 1 ≤ (m.sqrt:ℝ) := by exact_mod_cast ha.trans hs
  have hbudget : 235*((m.sqrt:ℝ)+2) ≤ (43-21*r)*m := by
    linarith only [hb,mul_le_mul_of_nonneg_right ((div_lt_iff₀ hpos).mp he).le
      (show 0 ≤ (m.sqrt:ℝ) by positivity),mul_le_mul_of_nonneg_left hu hpos.le]
  have hmain : 43*((m:ℝ)*m) ≤
      21*(complexity interpretation (single (directedHamiltonian m)) : ℝ) +
        235*m*((m.sqrt:ℝ)+2) := by exact_mod_cast hamiltonian_forward_finite m
  apply (le_div_iff₀ (sq_pos_of_pos hmpos)).mpr
  linarith only [hmain,mul_le_mul_of_nonneg_right hbudget hmpos.le]

end QGCT.Quantum
