module

public import QGCT.Quantum.ScopeHamiltonian
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# A 7/3 leading coefficient for directed Hamiltonicity

The fifth-root choice of scale gives a completely explicit error of
order m^(9/5), on every matrix size m. The limit statement uses m²
for the input length, so diagonal bits are included in the denominator.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

open Scope.Masking.Anchors

variable {m k q : ℕ} {C : Circuit signature (m*m) 1}

private lemma floor_power (hq : 2 ≤ q) (hm : m < (q+1)^5) : m ≤ (q+14)*q^4 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  linarith only [hm,Nat.zero_le r,Nat.zero_le (r^2),Nat.zero_le (r^3),Nat.zero_le (r^4)]

private lemma fourth_powers (hk : 2 ≤ k) (ha : 3*k ≤ 2*q) :
    (128*scale k+143)*k ≤ (51*k+206)*q^4 ∧
    14*(12*scale k+24) ≤ 261*q^4 := by
  have he : 81*k^4 ≤ 16*q^4 := by linarith only [Nat.pow_le_pow_left ha 4]
  have hs : scale k ≤ 4*k^4 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold scale
    linarith only [Nat.zero_le r,Nat.zero_le (r^2),Nat.zero_le (r^3),Nat.zero_le (r^4)]
  constructor
  · have h₁ : k ≤ k^4 := Nat.le_self_pow (by decide) _
    have h₂ : k^2 ≤ k^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₃ : k^3 ≤ k^4 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold scale
    linarith only [he,Nat.mul_le_mul_left k he,h₁,h₂,h₃,Nat.zero_le (k^4),Nat.zero_le (k^5)]
  linarith only [he,hs,Nat.pow_le_pow_left hk 4]

private lemma piece_arithmetic {G : ℕ} (hk : 2 ≤ k)
    (ha : 3*k ≤ 2*q) (hb : 2*q ≤ 3*k+2) (hu : m ≤ (q+14)*q^4)
    (hm : 12*scale k+24 ≤ m)
    (h : 14*k*(m*(m-1)) ≤ (6*k+60)*G + 11*k + 4*k*loss k m) :
    14*(m*m) ≤ 6*G + 261*m*q^4 := by
  have h₁ : 16*k+19 ≤ m := by
    have hs : 2*k ≤ scale k := (Nat.mul_le_mul_right k hk).trans (scale_le k)
    omega
  have h₂ : m*(m-1)+m = m*m := by
    rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have h₃ : 14*k*(m*m) ≤ (6*k+60)*G + (128*scale k+143)*k*m := by
    unfold loss at h
    linarith only [h,Nat.mul_le_mul_left k h₁,congrArg (fun a => k*a) h₂]
  have h₄ : 140*m + (128*scale k+143)*k ≤ 261*(k+10)*q^4 := by
    linarith only [hu,Nat.mul_le_mul_right (q^4) hb,(fourth_powers hk ha).1,Nat.zero_le (q^4)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+10 by omega)
  linarith only [h₃,Nat.mul_le_mul_right m h₄]

private lemma piece_small (hm : m ≤ 31*q^4) :
    14*(m*m) ≤ 6*complexity interpretation (single (directedHamiltonian m)) +
      261*m*q^4 := by
  by_cases h : 4 ≤ m
  · have he : m*(m-1)+m = m*m := by
      rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
    linarith only [hamiltonian_complexity h,he,h,hm,Nat.mul_le_mul_left m hm,
      Nat.mul_le_mul_left (q^4) h]
  linarith only [Nat.mul_le_mul_left m (show 14*m ≤ 261*q^4 by omega),
    Nat.zero_le (complexity interpretation (single (directedHamiltonian m)))]

theorem hamiltonian_piece_finite (m : ℕ) :
    14*(m*m) ≤ 6*complexity interpretation (single (directedHamiltonian m)) +
      261*m*(Nat.nthRoot 5 m)^4 := by
  let q := Nat.nthRoot 5 m
  let k := 2*q/3
  have hu : m < (q+1)^5 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have ha : 3*k ≤ 2*q := by unfold k;omega
  have hb : 2*q ≤ 3*k+2 := by unfold k;omega
  by_cases hk : 2 ≤ k
  · by_cases hm : 12*scale k+24 ≤ m
    · exact piece_arithmetic hk ha hb (floor_power (by omega) hu) hm
        (hamiltonian_piece_complexity hk hm)
    have ht := (fourth_powers hk ha).2
    have hs : 14*m ≤ 261*q^4 := by omega
    change 14*(m*m) ≤ _ + 261*m*q^4
    linarith only [Nat.mul_le_mul_left m hs,
      Nat.zero_le (complexity interpretation (single (directedHamiltonian m)))]
  apply piece_small
  change m ≤ 31*q^4
  have hd : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hd with h | h | h <;> rw [h] at hu ⊢ <;> norm_num at hu ⊢ <;> omega

theorem hamiltonian_piece_size (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    14*(m*m) ≤ 6*C.size + 261*m*(Nat.nthRoot 5 m)^4 :=
  (hamiltonian_piece_finite m).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (complexity_le_of_computes C hc)) _)

/-- On square input lengths, every coefficient smaller than 7/3
is eventually a lower bound on gates per input bit. -/
theorem hamiltonian_piece_ratio (r : ℝ) (hr : r < 7/3) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ) / (m:ℝ)^2 := by
  have hpos : 0 < 14-6*r := by linarith
  obtain ⟨a,ha⟩ := exists_nat_gt (261/(14-6*r))
  filter_upwards [eventually_ge_atTop (a^5),eventually_ge_atTop 1] with m hm hp
  let q := Nat.nthRoot 5 m
  have hq : a ≤ q := (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr hm
  have hs : q^5 ≤ m := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hp)
  have hu : 261/(14-6*r) < (q:ℝ) := ha.trans_le (by exact_mod_cast hq)
  have hb : 261*(q:ℝ)^4 ≤ (14-6*r)*m := by
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hpos).mp hu).le
      (show 0 ≤ (q:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_left (show (q:ℝ)^5 ≤ m by exact_mod_cast hs) hpos.le]
  have hmain : 14*((m:ℝ)*m) ≤
      6*(complexity interpretation (single (directedHamiltonian m)) : ℝ) +
        261*m*(q:ℝ)^4 := by exact_mod_cast hamiltonian_piece_finite m
  apply (le_div_iff₀ (sq_pos_of_pos hmpos)).mpr
  linarith only [hmain,mul_le_mul_of_nonneg_right hb hmpos.le]

end QGCT.Quantum
