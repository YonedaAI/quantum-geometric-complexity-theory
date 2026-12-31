module

public import QGCT.Masking.QueryRobust

/-!
# Explicit robust quantum query lower bounds for both Boolean resources

Let u=2^j with n≥4j+20. At distance 1024u² from every center there is
a table that defeats a panel of total budget below 2ⁿ/(16384u²).
Every signed translate still has size above u² and maximum price above
u after any 256u² edits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise QGCT.Moments QGCT.Voting

namespace Coherent

variable {n j u : ℕ} {I : Type*} [Fintype I]

theorem width_room (hn : 4*j+20 ≤ n) (hu : u = 2^j) :
    n + u^2 + 1 ≤ 2^n ∧ 4*(u+1)+n ≤ 2^n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h₁ : u^2 + 1 ≤ 2^l := by
    have hx : 1 ≤ u^2 := Nat.pow_pos (by rw [hu]; positivity)
    calc
      _ ≤ u^2*2 := by omega
      _ = 2^(j*2+1) := by rw [hu,pow_succ 2 (j*2),← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 4*(u+1) ≤ 2^l := by
    have hx : 0 < u := by rw [hu]; positivity
    calc
      _ ≤ u*8 := by omega
      _ = 2^(j+3) := by rw [hu,pow_add]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ := Nat.lt_two_pow_self (n := l)
  rw [pow_succ 2 l]
  omega

theorem width_count (hn : 4*j+20 ≤ n) (hu : u = 2^j) :
    circuitBits n (u^2) ≤ 193*n*u^2 ∧ classExponent n u ≤ 193*n*u^2 := by
  have hx : 0 < u := by rw [hu]; positivity
  have h₀ : 1 ≤ u^2 := Nat.pow_pos hx
  obtain ⟨ha,hb⟩ := width_room hn hu
  have h₁ : Nat.clog 2 (n+u^2+1) ≤ n := Nat.clog_le_of_le_pow ha
  have h₂ : Nat.log 2 (4*(u+1)+n) ≤ n := by
    have hh : 4*(u+1)+n < 2^(n+1) := hb.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega) hh)
  constructor
  · unfold circuitBits
    dsimp only
    have he := Nat.mul_le_mul_right (u^2) (show 3+Nat.clog 2 (n+u^2+1)*2 ≤ 3*n by omega)
    nlinarith [Nat.mul_le_mul_left n h₀]
  unfold classExponent
  have hm := Nat.mul_le_mul (show Nat.log 2 (4*(u+1)+n)*2+10 ≤ 3*n by omega)
    (Nat.pow_le_pow_left (show 4*(u+1) ≤ 8*u by omega) 2)
  nlinarith [Nat.mul_le_mul_left n h₀]

theorem Panel.barrier (P : Panel n I) (g : BooleanFunction n)
    (hn : 4*j+20 ≤ n) (hu : u = 2^j) (hP : 16384*(u:ℝ)^2*P.budget < 2^n) :
    ∃ f, edits f g = 1024*u^2 ∧ HardBall f (u^2) u (256*u^2) ∧ ∀ i,
      |(P.test i).accept g - (P.test i).accept f| < P.gap i := by
  obtain ⟨hc,hp⟩ := width_count hn hu
  let b := n-(2*j+10)
  have hh : n ≤ 2*b := by unfold b; omega
  have h₀ : 1 ≤ u^2 := Nat.pow_pos (by rw [hu]; positivity)
  apply P.robust (b := b) g hc hp
  · have h₁ := Nat.mul_le_mul_right (u^2) hh
    have h₂ := Nat.mul_le_mul_right (u^2) (show 20 ≤ n by omega)
    nlinarith [Nat.mul_le_mul_left n h₀]
  · rw [hu,← pow_mul,show 1024 = (2:ℕ)^10 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
  push_cast
  linarith only [hP]

end Coherent

end QGCT.Masking
