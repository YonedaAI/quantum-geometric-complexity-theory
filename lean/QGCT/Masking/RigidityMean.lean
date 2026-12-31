module

public import QGCT.Masking.RigidityFourier

/-!
# The extra cost of a nonzero mean

When the Boolean sign has nonzero mean, add one independent sign and
multiply all the old characters and the function by it. The new sign
is itself active. This strengthens the fiber bound by one extra factor
in the linear term without changing the ambient power of two.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

variable {D I : Type*}

def enlarged (Y : I → D → ℤ) (i : Option I) (z : D × Bool) :=
  zs z.2 * Option.elim' 1 (fun j => Y j z.1) i

def balanced (H : D → ℤ) (z : D × Bool) := zs z.2 * H z.1

theorem enlarged_block (Y : I → D → ℤ) (T : Finset (Option I)) (x : D) (b : Bool) :
    block (enlarged Y) T (x,b) = zs b ^ T.card * block Y (eraseNone T) x := by
  simp only [block,enlarged,prod_mul_distrib,prod_const,prod_eraseNone]

variable [Fintype D]

theorem concentration_with_mean (Y : I → D → ℤ) (S : Finset I) (H : D → ℤ)
    (hy : ∀ i x, Y i x ^ 2 = 1) (hh : ∀ x, H x ^ 2 = 1)
    (hzero : ∀ T ⊆ S, T.Nonempty → ∑ x, block Y T x = 0)
    (hhigh : ∀ T ⊆ S, 1 < T.card → ∑ x, H x * block Y T x = 0)
    (hactive : ∀ i ∈ S, corr Y H i ≠ 0) :
    ((2 : ℤ)^S.card ∣ ∑ x, H x) ∧
      (S.card : ℤ) * 2^S.card + |∑ x, H x| ≤ Fintype.card D := by
  classical
  have he (T : Finset (Option I)) (ht : T ⊆ S.insertNone) : eraseNone T ⊆ S := by
    simpa only [eraseNone_insertNone] using eraseNone.monotone ht
  have her (T : Finset (Option I)) : T.card ≤ (eraseNone T).card + 1 := by
    by_cases hn : none ∈ T
    · rw [card_eraseNone_of_mem hn]
      omega
    rw [card_eraseNone_of_notMem hn]
    omega
  have h0 (T : Finset (Option I)) (ht : T ⊆ S.insertNone) (hp : T.Nonempty) :
      ∑ z, block (enlarged Y) T z = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [enlarged_block]
    by_cases hn : (eraseNone T).Nonempty
    · rw [sum_comm]
      simp [← mul_sum,hzero _ (he T ht) hn]
    have h1 : T.card = 1 := by
      have := her T
      rw [← card_pos] at hp hn
      omega
    simp [h1]
  have h1 (T : Finset (Option I)) (ht : T ⊆ S.insertNone) (hp : T.card ≠ 1) :
      ∑ z, balanced H z * block (enlarged Y) T z = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [enlarged_block,balanced]
    rcases Nat.even_or_odd T.card with hn|hn
    · simp [hn.neg_one_pow]
    have hc : 1 < (eraseNone T).card := by
      obtain ⟨j,hj⟩ := hn
      have := her T
      omega
    have hz := hhigh _ (he T ht) hc
    simp [hn.neg_one_pow,sum_add_distrib,hz]
  have he0 : corr (enlarged Y) (balanced H) none = 2 * ∑ x, H x := by
    simp [corr,Fintype.sum_prod_type,enlarged,balanced,sum_add_distrib,two_mul]
  have he1 (i : I) : corr (enlarged Y) (balanced H) (some i) = 2 * corr Y H i := by
    simp [corr,Fintype.sum_prod_type,enlarged,balanced,sum_add_distrib,two_mul]
  have heY (i : Option I) (z : D × Bool) : enlarged Y i z ^ 2 = 1 := by
    cases i <;> simp [enlarged,mul_pow,hy]
  have heH (z : D × Bool) : balanced H z ^ 2 = 1 := by simp [balanced,mul_pow,hh]
  obtain ⟨hd,hb⟩ := fiber_parameters _ _ _ heY heH h0 h1
  rw [card_insertNone,pow_succ'] at hd
  constructor
  · have hz := hd none none_mem_insertNone
    rw [he0] at hz
    exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hz
  have hl (i : I) (hi : i ∈ S) : (2 : ℤ)^S.card ≤ |corr Y H i| := by
    have hi' := hd (some i) (some_mem_insertNone.mpr hi)
    rw [he1] at hi'
    exact Int.le_of_dvd (abs_pos.mpr (hactive i hi))
      ((dvd_abs _ _).mpr ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hi'))
  have hs := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul] at hs
  rw [sum_insertNone,Fintype.card_prod,Fintype.card_bool] at hb
  simp only [he0,he1,abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2),← mul_sum] at hb
  push_cast at hb
  linarith only [hs,hb]

theorem SignSystem.Minimal.bound_with_mean {M : SignSystem I D} {A S : Finset I}
    {H : D → ℤ} {N : ℤ} {c : I → ℤ}
    (h : M.Minimal A S) (hn : N ≠ 0)
    (hexp : ∀ x, N * H x = ∑ i ∈ A, c i * M.Y i x)
    (hh : ∀ x, H x ^ 2 = 1)
    (hactive : ∀ i ∈ A, corr M.Y H i ≠ 0) :
    ((2 : ℤ)^S.card ∣ ∑ x, H x) ∧
      (S.card : ℤ) * 2^S.card + |∑ x, H x| ≤ Fintype.card D := by
  apply concentration_with_mean M.Y S H M.sign_sq hh h.independent _
    (fun i hi => hactive i (h.1 hi))
  intro T ht hne
  by_contra hp
  obtain ⟨i,hi,he⟩ := SignSystem.block_frequency hn hexp T hp
  exact hne.not_ge (h.isolated T ht i hi he)

end Rigidity

end QGCT.Masking
