module

public import QGCT.Masking.RigidityRelations
public import Mathlib.Data.Nat.Log

/-!
# An integer bound on the length of a shortest sign relation

An expansion of a balanced Boolean sign in active characters forces
all its correlations on the span of a minimal relation to vanish,
except those at the singleton characters. The integral fiber count
then bounds the relation length.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

namespace SignSystem

variable {D I : Type*} [Fintype D] {M : SignSystem I D} {A S : Finset I}
    {H : D → ℤ} {N : ℤ} {c : I → ℤ}

theorem block_frequency (hn : N ≠ 0)
    (hexp : ∀ x, N * H x = ∑ i ∈ A, c i * M.Y i x)
    (T : Finset I) (h : ∑ x, H x * block M.Y T x ≠ 0) :
    ∃ i ∈ A, ∀ x, block M.Y T x = M.Y i x := by
  have ht : ∑ i ∈ A, c i * (∑ x, M.Y i x * block M.Y T x) ≠ 0 := by
    convert mul_ne_zero hn h using 1
    rw [mul_sum]
    simp only [mul_sum,← mul_assoc,hexp,sum_mul]
    exact sum_comm
  obtain ⟨i,hi,hs⟩ := exists_ne_zero_of_sum_ne_zero ht
  refine ⟨i,hi,fun x => ?_⟩
  have he : M.Y i x * block M.Y T x = 1 := by
    apply M.trivial_of_sum (fun y => M.Y i y * block M.Y T y) _ (right_ne_zero_of_mul hs)
    intro a y
    rw [M.sign_act,M.block_act]
    ring
  calc
    _ = M.Y i x * (M.Y i x * block M.Y T x) := by
      rw [← mul_assoc,← sq,M.sign_sq,one_mul]
    _ = _ := by rw [he,mul_one]

theorem Minimal.bound (h : M.Minimal A S) (hn : N ≠ 0)
    (hexp : ∀ x, N * H x = ∑ i ∈ A, c i * M.Y i x)
    (hh : ∀ x, H x ^ 2 = 1) (hmean : ∑ x, H x = 0)
    (hactive : ∀ i ∈ A, corr M.Y H i ≠ 0) :
    S.card * 2^S.card ≤ Fintype.card D := by
  apply concentration M.Y S H M.sign_sq hh h.independent _ (fun i hi => hactive i (h.1 hi))
  intro T ht hne
  by_contra hp
  obtain ⟨i,hi,he⟩ := block_frequency hn hexp T hp
  have hle := h.isolated T ht i hi he
  have he0 : T = ∅ := card_eq_zero.mp (by omega)
  simp [he0,block,hmean] at hp

end SignSystem

theorem threshold_le_of_length {n k L : ℕ}
    (hl : 2*k + 2 ≤ L) (hu : L * 2^L ≤ 2^(n+2)) :
    2*k + Nat.clog 2 (2*k+2) ≤ n := by
  have he : (2*k+2) * 2^(2*k+2) ≤ 2^(n+2) :=
    (Nat.mul_le_mul hl (Nat.pow_le_pow_right (by decide) hl)).trans hu
  have hz : 2*k+2 ≤ n+2 := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*k+2)).trans he
  have hc : Nat.clog 2 (2*k+2) ≤ n-2*k := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2*k+2))
    rw [← pow_add, show n-2*k+(2*k+2) = n+2 by omega]
    exact he
  omega

end Rigidity

end QGCT.Masking
