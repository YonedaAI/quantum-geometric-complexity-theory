module

public import QGCT.Masking.NoiseEdits

/-!
# The sparse error scale for recovery with exceptions

At order 2k use floor(ε·2^n/(4k)), or the whole cube for order
zero. This many arbitrary edits are invisible at tolerance ε under
both comparisons. Conversely, the number of errors needed to restore
all signed symmetries is at most a constant multiple up to rounding.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n k : ℕ} {f g : BooleanFunction n} {ε : ℝ}

def radius (n k : ℕ) (ε : ℝ) : ℕ :=
  if k = 0 then 2^n else ⌊ε * 2^n / (4*k)⌋₊

theorem radius_lower (hε : 0 ≤ ε) :
    4 * (k:ℝ) * radius n k ε ≤ ε * 2^n := by
  by_cases hk : k = 0
  · rw [hk,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  rw [radius,ite_eq_right hk,mul_comm,← le_div_iff₀ (by positivity : (0:ℝ) < 4*k)]
  exact Nat.floor_le (by positivity)

theorem radius_upper (hk : 0 < k) :
    ε * 2^n ≤ 4 * (k:ℝ) * (radius n k ε + 1) := by
  rw [radius,ite_eq_right hk.ne',mul_comm (4 * (k:ℝ)),← div_le_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le

theorem radius_le (hε : 0 ≤ ε) (he : ε ≤ 1) : radius n k ε ≤ 2^n := by
  by_cases hk : k = 0
  · simp [radius,hk]
  have hb : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hh : (radius n k ε : ℝ) ≤ 2^n := calc
    _ ≤ 4 * (k:ℝ) * radius n k ε := le_mul_of_one_le_left (by positivity) (by linarith)
    _ ≤ ε * 2^n := radius_lower hε
    _ ≤ 2^n := mul_le_of_le_one_left (by positivity) he
  exact_mod_cast hh

theorem radius_close (hε : 0 ≤ ε) (h : edits f g ≤ radius n k ε) :
    TVClose f g (2*k) ε ∧ EvenClose f g k ε := by
  have hh : 4 * (k:ℝ) * edits f g ≤ ε * 2^n := le_trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)) (radius_lower hε)
  constructor
  · intro S hs
    apply (tv_edits f g _ S hs).trans
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
    push_cast
    nlinarith
  intro xs
  exact (even_edits f g k xs).trans ((div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr hh)

theorem reflexive (f : BooleanFunction n) : SignedReadout f f :=
  signedReadout_iff.mpr fun _ _ h => h

theorem EvenClose.repair_near (h : EvenClose f g k ε) (he : ε ≤ 1/4)
    (u : BooleanFunction n) :
    ∃ w, SignedReadout w u ∧ edits f w ≤ 4 * (radius n k ε + 1) + 16 * edits g u := by
  by_cases hk : k = 0
  · exact ⟨u,reflexive _,(edits_le _ _).trans (by simp [radius,hk]; omega)⟩
  by_cases ha : 2^n ≤ 16 * edits g u
  · exact ⟨u,reflexive _,(edits_le _ _).trans (by omega)⟩
  let a := 16 * edits g u
  have ht : ∃ t : ℕ, 0 < t ∧ t ≤ k ∧ t * a ≤ 2^n ∧ (t = k ∨ 2^n ≤ 2 * (t*a)) := by
    by_cases hsmall : k*a ≤ 2^n
    · exact ⟨k,Nat.pos_of_ne_zero hk,le_rfl,hsmall,Or.inl rfl⟩
    have hap : 0 < a := Nat.pos_of_ne_zero (fun h0 => hsmall (by simp [h0]))
    have h₁ : 0 < 2^n/a := Nat.div_pos (le_of_not_ge ha) hap
    have h₂ := Nat.mod_lt (2^n) hap
    have h₃ := Nat.mod_add_div (2^n) a
    rw [mul_comm a] at h₃
    refine ⟨2^n/a,h₁,?_,Nat.div_mul_le_self _ _,Or.inr ?_⟩
    · exact le_of_not_gt (fun h' => hsmall ((Nat.mul_le_mul_right _ h'.le).trans
        (Nat.div_mul_le_self _ _)))
    have hl := Nat.mul_le_mul_right a h₁
    omega
  obtain ⟨t,htp,htk,hta,htb⟩ := ht
  have hc : 16 * (t:ℝ) * edits g u ≤ 2^n := by
    rw [mul_comm (16:ℝ),mul_assoc]
    exact_mod_cast hta
  have hε : ε + 4 * (t:ℝ) * edits g u / 2^n ≤ 1/2 := by
    have hh : 4 * (t:ℝ) * edits g u / 2^n ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
      linarith
    linarith
  obtain ⟨w,hw,hd⟩ := ((h.truncate htk).change u).repair htp hε
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at hd
  have hr : ε * 2^n ≤ 4 * (t:ℝ) * (radius n k ε + 1) + 8 * t * edits g u := by
    rcases htb with rfl|htb
    · exact (radius_upper htp).trans (le_add_of_nonneg_right (by positivity))
    have h₁ : (2:ℝ)^n ≤ 2 * ((t:ℝ) * (16 * edits g u)) := by exact_mod_cast htb
    exact (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2^n)).trans
      (by nlinarith [show (0:ℝ) ≤ t * (radius n k ε + 1) by positivity])
  have hh : (edits f w:ℝ) ≤ 4 * (radius n k ε + 1) + 16 * (edits g u:ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < t)
    nlinarith
  exact ⟨w,hw,by exact_mod_cast hh⟩

theorem radius_double (hε : 0 ≤ ε) :
    radius n k (2 * ε) ≤ 2 * (radius n k ε + 1) := by
  by_cases hk : k = 0
  · simp [radius,hk]; omega
  have hh : (radius n k (2 * ε):ℝ) ≤ 2 * (radius n k ε + 1) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4*k)
    apply (radius_lower (by positivity : 0 ≤ 2 * ε)).trans
    linarith only [radius_upper (n := n) (ε := ε) (Nat.pos_of_ne_zero hk)]
  exact_mod_cast hh

theorem repair_near (h : TVClose f g (2*k) ε ∨ EvenClose f g k ε)
    (hε : 0 ≤ ε) (he : ε ≤ 1/8) (u : BooleanFunction n) :
    ∃ w, SignedReadout w u ∧ edits f w ≤ 8 * radius n k ε + 12 + 16 * edits g u := by
  have hh : EvenClose f g k (2 * ε) := by
    rcases h with h|h
    · exact h.entries _ le_rfl
    exact fun xs => (h xs).trans (by linarith)
  obtain ⟨w,hw,hc⟩ := hh.repair_near (by linarith) u
  have hr := radius_double (n := n) (k := k) hε
  exact ⟨w,hw,by omega⟩

end Noise

end QGCT.Masking
