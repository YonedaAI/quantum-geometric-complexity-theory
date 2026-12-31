module

public import QGCT.Masking.QueryMargin

/-!
# Extracting a polynomial reconstruction parameter at arbitrary query budgets

When ε·2ⁿ ≤ T²p, choose B at least 1024(n+1)(p+1) and large enough
to resolve at order 2T. For T > 256(n+1) reserve n+1 calls for the
base comparison and use the rest in controlled rotations.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics

namespace Coherent

variable {n T q l p B : ℕ} {ε : ℝ}

theorem slack (hl : 0 < l) (hq : 0 < q) (hT : T ≤ 256*l*q)
    (hB : 1024*q*(p+1) ≤ B) (he : ε*2^n ≤ ((T^2:ℕ):ℝ)*p) :
    8*ε*2^n < (l:ℝ)^2 * (B:ℝ)^2 := by
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8)).trans_lt
  suffices 8*(T^2*p) < l^2*B^2 by exact_mod_cast this
  calc
    _ ≤ 8*((256*l*q)^2*p) := by gcongr
    _ < l^2*(1024*q*(p+1))^2 := by
      have hh : p < 2*(p+1)^2 := by nlinarith
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_left hh (by positivity : 0 < 8*(256*l*q)^2)).trans_eq
        (by ring)
    _ ≤ _ := by gcongr

theorem margin_of_budget (hB : 1024*(n+1)*(p+1) ≤ B)
    (hr : Resolves n B T) (he : ε*2^n ≤ ((T^2:ℕ):ℝ)*p)
    (h₀ : 0 ≤ ε) (h₁ : ε < 1) : Margin n T B ε := by
  have hb : 2 ≤ B := by nlinarith
  refine ⟨by omega,?_⟩
  by_cases ht : T ≤ 256*(n+1)
  · have hh := slack (l := 1) (by decide) (Nat.succ_pos _) (by simpa using ht) hB he
    rw [Nat.cast_one,one_pow,one_mul] at hh
    refine ⟨T,hr,Or.inl ⟨rfl,?_⟩⟩
    linarith only [hh,mul_nonneg h₀ (by positivity : (0:ℝ) ≤ 2^n)]
  have hres : Resolves n B (n+1) :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  let l := T / (128*(n+1))
  have hl : 0 < l := Nat.div_pos (by omega) (by omega)
  have ht₁ : 128*l*(n+1) ≤ T := by
    rw [mul_right_comm]
    exact Nat.mul_div_le _ _
  have ht₂ : T ≤ 256*l*(n+1) := by
    have hh : T < 128*(n+1)*(l+1) := Nat.lt_mul_div_succ _ (by omega)
    apply hh.le.trans
    calc
      _ ≤ 128*(n+1)*(2*l) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact ⟨n+1,hres,Or.inr ⟨l,ht₁,h₁,slack hl (Nat.succ_pos _) ht₂ hB he⟩⟩

def Resolution (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  (fun n : ℕ => (n : ℝ)/Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧
    (∀ᶠ n in atTop, e n < 1) ∧ Noise.Precision (fun n => T n ^ 2) e

theorem Resolution.margin {T : ℕ → ℕ} {e : ℕ → ℝ}
    (h : Resolution T e) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, Margin n (T n) (B n) (e n) := by
  obtain ⟨d,hd⟩ := ((scale_iff_bigO T).mpr h.1).resolves_even
  obtain ⟨p,hp,hh⟩ := h.2.2
  let B := fun n => n^d + 1024*(n+1)*(p n+1)
  refine ⟨B,by unfold B; fun_prop,?_⟩
  filter_upwards [hd,hh,he,h.2.1] with n hn h₁ h₂ h₃
  exact margin_of_budget (Nat.le_add_left _ _)
    (hn.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)) h₁ h₂ h₃

end Coherent

end QGCT.Masking
