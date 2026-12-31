module

public import QGCT.Locality.Subcube

/-!
# Matching width and dimension scales for local price certificates
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

open Filter

theorem width_lower :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ 2^n →
      ∃ (p : Model n Unit) (g : BooleanFunction n),
        (∀ i, (p.row i).points.card ≤ k) ∧
        Rate k < 2 * p.total univ (inputs n) g := by
  obtain ⟨N,hN⟩ := Boolean.Shannon.lt_complexity
  filter_upwards [eventually_ge_atTop (2^(N+1))] with k hk n hn
  let m := Nat.log 2 k
  have hm : N+1 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have hm' : 0 < m := by omega
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  have he : 2^m ≤ k := Nat.pow_log_le_self 2 hk'.ne'
  have ha : m ≤ n := le_of_not_gt fun h =>
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge (he.trans hn)
  obtain ⟨f,hf⟩ := hN m (by omega)
  obtain ⟨p,g,hp,hg⟩ := Subcube.extend hm' ha f
  refine ⟨p,g,fun i => (hp i).trans he,lt_of_le_of_lt ?_
    (mul_lt_mul_of_pos_left (hf.trans_le hg) (by norm_num : (0:ℝ) < 2))⟩
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  rw [pow_succ,mul_comm] at hh
  have hh' : (k:ℝ) ≤ 2 * 2^m := by exact_mod_cast hh.le
  rw [Rate,← mul_div_assoc]
  exact div_le_div₀ (by positivity) hh' (by positivity) (by unfold m; linarith)

theorem attainable :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ 2^n → ∀ m : ℕ, n ≤ 2^m → m+2 ≤ k →
      ∃ (I : Type) (_ : Fintype I) (p : Model n I) (g : BooleanFunction n),
        (∀ i, (p.row i).points.card ≤ k) ∧
        (n:ℝ) + Rate k ≤ 4 * p.total univ (inputs n) g := by
  filter_upwards [width_lower] with k hk n hn m h₁ h₂
  rcases le_total (n:ℝ) (Rate k) with h|h
  · obtain ⟨p,g,hp,hg⟩ := hk n hn
    exact ⟨Unit,inferInstance,p,g,hp,by linarith⟩
  obtain ⟨p,hp,hg⟩ := Signs.linear n m h₁
  exact ⟨Fin n,inferInstance,p,Signs.nor n,fun i => (hp i).trans h₂,by linarith⟩

end QGCT.Locality
