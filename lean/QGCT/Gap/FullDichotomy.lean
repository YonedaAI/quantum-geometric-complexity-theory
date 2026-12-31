module

public import QGCT.Gap.FullSavings

/-!
# A finite criterion for linear price loss on parity

Either parity is priced exactly at every arity, or one fixed
batch saves a linear number of gates at every sufficiently large
arity. The witness may be a computation of arbitrary simultaneous
outputs whose XOR recovers parity.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k m n N M : ℕ}

def optimum (k : ℕ) := maximumPrice {parity (k+1)}
def Exact : Prop := ∀ k, optimum k = 4*(k:ℝ)

theorem units_le (k N : ℕ) : N*optimum k ≤ (copies k N:ℝ) :=
  ((bounded_overhead {parity (k+1)}).choose_spec N).1

theorem optimum_le (k : ℕ) : optimum k ≤ 4*(k:ℝ) := by
  have h := (units_le k 1).trans (Nat.cast_le.mpr (copies_le k 1))
  simpa using h

theorem exact_iff (k : ℕ) : optimum k = 4*(k:ℝ) ↔ ∀ N, copies k N = 4*k*N := by
  constructor
  · intro h N
    have he := units_le k N
    rw [h,mul_comm] at he
    exact le_antisymm (copies_le k N) (by exact_mod_cast he)
  intro h
  apply le_antisymm (optimum_le k)
  rw [optimum,price_eq_infimum]
  apply le_ciInf
  intro N
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr
  exact_mod_cast (h (N+1)).ge

theorem failure_iff : ¬Exact ↔ ∃ k N, copies k N < 4*k*N := by
  simp only [Exact,exact_iff]
  push Not
  apply exists_congr
  intro k
  apply exists_congr
  intro N
  exact (copies_le k N).lt_iff_ne.symm

theorem readout_iff : ¬Exact ↔
    ∃ k r N, 0 < r ∧ ∃ F : BitString (k+1) → BitString r,
      parity r ∘ F = parity (k+1) ∧ batchCost (Voting.coordinates F) N < 4*(k+1-r)*N := by
  rw [failure_iff]
  constructor
  · rintro ⟨k,N,h⟩
    let F : BitString (k+1) → BitString 1 := single (parity (k+1))
    have h₁ : parity 1 ∘ F = parity (k+1) := by
      funext x
      change parityOn (univ : Finset (Fin 1)) (F x) = _
      rw [show (univ : Finset (Fin 1)) = {0} by decide,parityOn_singleton]
      rfl
    have h₂ : Voting.coordinates F = {parity (k+1)} := by
      ext g
      simp [Voting.coordinates,F]
    exact ⟨k,1,N,Nat.one_pos,F,h₁,by rw [h₂,Nat.add_sub_cancel]; exact h⟩
  rintro ⟨k,r,N,hr,_,h,hb⟩
  exact ⟨k,N,saving_readout hr h hb⟩

theorem witness_pos (h : copies k N < 4*k*N) : 0 < k ∧ 0 < N := by
  by_cases hk : k = 0
  · simp [hk] at h
  by_cases hn : N = 0
  · simp [hn] at h
  omega

theorem price_amplify (h : copies k N < 4*k*N) (m : ℕ) :
    N*optimum m + ((m/k:ℕ):ℝ) ≤ 4*(m:ℝ)*N := by
  have he := amplify_one h m N
  rw [Nat.div_self (witness_pos h).2,Nat.mul_one] at he
  exact (add_le_add_left (units_le m N) _).trans (by exact_mod_cast he)

theorem floor_scale (hk : 0 < k) (hm : k ≤ m) : m ≤ 2*k*(m/k) := by
  have h₁ := Nat.mod_lt m hk
  have h₂ := Nat.mod_add_div m k
  have h₃ := Nat.mul_le_mul_left k ((Nat.le_div_iff_mul_le hk).mpr
    (show 1*k ≤ m by simpa using hm))
  rw [mul_assoc]
  omega

theorem price_linear (h : copies k N < 4*k*N) (hm : k ≤ m) :
    optimum m ≤ (4-1/(2*(k:ℝ)*N))*m := by
  obtain ⟨hk,hp⟩ := witness_pos h
  have hh : (m:ℝ) ≤ 2*k*((m/k:ℕ):ℝ) := by exact_mod_cast floor_scale hk hm
  have hb : (0:ℝ) < 2*k*N := by positivity
  rw [sub_mul,one_div,inv_mul_eq_div,le_sub_iff_add_le,← le_sub_iff_add_le',
    div_le_iff₀ hb]
  linarith only [hh,mul_le_mul_of_nonneg_left (price_amplify h m)
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem dichotomy : Exact ∨ ∃ k N, 0 < k ∧ 0 < N ∧
    (∀ m M, copies m M + (m/k)*(M/N) ≤ 4*m*M) ∧
    (∀ m ≥ k, optimum m ≤ (4-1/(2*(k:ℝ)*N))*m) := by
  by_cases he : Exact
  · exact Or.inl he
  obtain ⟨k,N,h⟩ := failure_iff.mp he
  obtain ⟨hk,hN⟩ := witness_pos h
  exact Or.inr ⟨k,N,hk,hN,amplify_one h,fun _ hm => price_linear h hm⟩

end QGCT.Gap.Slices.Full
