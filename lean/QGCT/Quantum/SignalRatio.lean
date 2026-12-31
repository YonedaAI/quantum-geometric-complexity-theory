module

public import QGCT.Quantum.SignalBound

/-!
# An explicit square-root correction in the number of vertices

Choosing the test size of order √m gives a bound on all matrix lengths
with error of order m^(3/2). The resulting leading coefficient 83/41
is a lower bound on the number of gates per input bit.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

private theorem signal_arithmetic {M s : ℕ} (hk : 1 ≤ k)
    (h₁ : 6*k ≤ s) (h₂ : s+1 ≤ 6*(k+1)) (hm : 1 ≤ m)
    (hs : m ≤ (s+1)*(s+1))
    (h : (166*k+78)*(m*m) ≤ (82*k+80)*M +
      (2928*k*k + 3402*k + 960)*m + (168*k+160)) :
    83*(m*m) ≤ 41*M + 500*m*(s+2) := by
  have he : m ≤ 6*(k+1)*(s+2) := hs.trans (Nat.mul_le_mul h₂ (by omega))
  have hc : 3442*m + 41*((2928*k*k + 3402*k + 960) + (168*k+160)) ≤
      (82*k+80)*500*(s+2) := by
    have hu := Nat.mul_le_mul_left (20348*k+19348) (show 6*k+2 ≤ s+2 by omega)
    linarith only [he,hu,hk,Nat.zero_le (k*k)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 82*k+80 by omega)
  linarith only [h,Nat.mul_le_mul_right m hc,Nat.mul_le_mul_left (168*k+160) hm]

theorem hamiltonian_signal_finite (m : ℕ) :
    83*(m*m) ≤ 41*complexity interpretation (single (directedHamiltonian m)) +
      500*m*(m.sqrt+2) := by
  let s := m.sqrt
  let k := s/6
  have h₁ : 6*k ≤ s := by unfold k; omega
  have h₂ : s+1 ≤ 6*(k+1) := by unfold k; omega
  have hs : m ≤ (s+1)*(s+1) := (Nat.lt_succ_sqrt m).le
  by_cases hl : 18 ≤ s
  · have hm : 60*k+50 ≤ m := by
      have hm' : 18*s ≤ m := (Nat.mul_le_mul_right s hl).trans (Nat.sqrt_le m)
      omega
    have hk : 1 ≤ k := by omega
    exact signal_arithmetic hk h₁ h₂ (by omega) hs (hamiltonian_signal_complexity hk hm)
  by_cases hm : 4 ≤ m
  · have h := hamiltonian_complexity hm
    have he : m*(m-1) + m = m*m := by
      rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
    have hu : m ≤ 18*(s+1) := hs.trans (Nat.mul_le_mul_right _ (by omega))
    change 83*(m*m) ≤ _ + 500*m*(s+2)
    linarith only [h,he,Nat.mul_le_mul_right m hu,hm,Nat.zero_le (m*s)]
  have hu := Nat.mul_le_mul_right m (show m ≤ 4 by omega)
  linarith only [hu,Nat.zero_le m,Nat.zero_le (m*m.sqrt),
    Nat.zero_le (complexity interpretation (single (directedHamiltonian m)))]

theorem hamiltonian_signal_size (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    83*(m*m) ≤ 41*C.size + 500*m*(m.sqrt+2) :=
  (hamiltonian_signal_finite m).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (complexity_le_of_computes C hc)) _)

/-- A concrete coefficient with no additive error. -/
theorem hamiltonian_two_point_zero_two (hm : 7728400 ≤ m) :
    101*(m*m) ≤ 50*complexity interpretation (single (directedHamiltonian m)) := by
  have hs : 2780 ≤ m.sqrt := Nat.le_sqrt.mpr hm
  have h : 2780*m.sqrt ≤ m := (Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le m)
  have h' : 25000*(m.sqrt + 2) ≤ 9*m := by omega
  linarith only [hamiltonian_signal_finite m,Nat.mul_le_mul_left m h']

theorem hamiltonian_signal_ratio (r : ℝ) (hr : r < 83/41) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ) / (m:ℝ)^2 := by
  have hpos : 0 < 83-41*r := by linarith
  obtain ⟨l,hl⟩ := exists_nat_gt (1500/(83-41*r))
  let a := l+1
  have ha : 1 ≤ a := Nat.succ_pos _
  have he : 1500/(83-41*r) < (a:ℝ) := hl.trans_le (by exact_mod_cast Nat.le_succ l)
  filter_upwards [eventually_ge_atTop (a*a)] with m hm
  have hs : a ≤ m.sqrt := Nat.le_sqrt.mpr hm
  have hmpos : 0 < (m:ℝ) := by
    exact_mod_cast (Nat.mul_pos ha ha).trans_le hm
  have hu : (a:ℝ)*m.sqrt ≤ m := by
    exact_mod_cast (Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le m)
  have hb : 1 ≤ (m.sqrt:ℝ) := by exact_mod_cast ha.trans hs
  have hbudget : 500*((m.sqrt:ℝ)+2) ≤ (83-41*r)*m := by
    linarith only [hb,mul_le_mul_of_nonneg_right ((div_lt_iff₀ hpos).mp he).le
      (show 0 ≤ (m.sqrt:ℝ) by positivity),mul_le_mul_of_nonneg_left hu hpos.le]
  have hmain : 83*((m:ℝ)*m) ≤
      41*(complexity interpretation (single (directedHamiltonian m)) : ℝ) +
        500*m*((m.sqrt:ℝ)+2) := by exact_mod_cast hamiltonian_signal_finite m
  apply (le_div_iff₀ (sq_pos_of_pos hmpos)).mpr
  linarith only [hmain,mul_le_mul_of_nonneg_right hbudget hmpos.le]

end QGCT.Quantum
