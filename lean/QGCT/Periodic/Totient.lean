module

public import QGCT.Periodic.Dual

/-!
# A finite cutoff for small dual certificates

Only two primes above seven can divide an integer whose totient is
less than 1000. The resulting ratio bound is enough for short windows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset

private theorem tiny :
    ∀ s ∈ ({2,3,5,7} : Finset ℕ).powerset,
      8 * (∏ p ∈ s, p) ≤ 35 * (∏ p ∈ s, (p - 1)) := by decide +kernel

private theorem large (p : ℕ) (hp : p.Prime) (h : p ∉ ({2,3,5,7} : Finset ℕ)) :
    11 ≤ p := by
  by_contra! hl
  exact h ((show ∀ j : Fin 11, j.val.Prime → j.val ∈ ({2,3,5,7} : Finset ℕ) by
    decide +kernel) ⟨p,hl⟩ hp)

theorem conductor {q : ℕ} (hq : 0 < q) (h : q.totient < 1000) : q ≤ 6 * q.totient := by
  let s := q.primeFactors ∩ ({2,3,5,7} : Finset ℕ)
  let b := q.primeFactors \ s
  have hs : s ⊆ q.primeFactors := inter_subset_left
  have hb (p : ℕ) (hp : p ∈ b) : 11 ≤ p := by
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    exact large p (Nat.prime_of_mem_primeFactors hp)
      (fun e => hp' (mem_inter.mpr ⟨hp,e⟩))
  have hb' : b ⊆ q.primeFactors := sdiff_subset
  have hc : b.card ≤ 2 := by
    by_contra! he
    have hc : 1000 ≤ q.totient := calc
      1000 = 10 ^ 3 := by decide
      _ ≤ 10 ^ b.card := Nat.pow_le_pow_right (by decide) he
      _ = ∏ _ ∈ b, 10 := (prod_const _).symm
      _ ≤ ∏ p ∈ b, (p - 1) := prod_le_prod fun p hp => by have := hb p hp; omega
      _ ≤ ∏ p ∈ q.primeFactors, (p - 1) := prod_le_prod_of_subset_of_one_le hb'
        (fun p hp _ => Nat.le_sub_one_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
      _ ≤ _ := by
        rw [Nat.totient_eq_div_primeFactors_mul]
        exact Nat.le_mul_of_pos_left _ (Nat.div_pos
          (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
          (prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos))
    exact h.not_ge hc
  have hbig : (∏ p ∈ b, 10 * p) ≤ ∏ p ∈ b, 11 * (p - 1) :=
    prod_le_prod fun p hp => by have := hb p hp; omega
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at hbig
  have hsmall := tiny s (mem_powerset.mpr inter_subset_right)
  have hall := Nat.mul_le_mul hbig hsmall
  rw [mul_mul_mul_comm,mul_mul_mul_comm (11 ^ b.card),
    show (∏ p ∈ b, p) * (∏ p ∈ s, p) = ∏ p ∈ q.primeFactors, p from prod_sdiff hs,
    show (∏ p ∈ b, (p - 1)) * (∏ p ∈ s, (p - 1)) = ∏ p ∈ q.primeFactors, (p - 1) from prod_sdiff hs] at hall
  have hc' : 11 ^ b.card * 35 ≤ 10 ^ b.card * 8 * 6 := by
    generalize b.card = m at hc ⊢
    interval_cases m <;> decide
  replace hall := hall.trans (Nat.mul_le_mul_right _ hc')
  rw [mul_assoc (10 ^ b.card * 8)] at hall
  replace hall := Nat.le_of_mul_le_mul_left hall (by positivity)
  have he := Nat.totient_mul_prod_primeFactors q
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ p ∈ q.primeFactors, (p - 1) from
    prod_pos fun _ hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  rw [← he,mul_comm 6,mul_assoc]
  exact Nat.mul_le_mul_left _ hall

end QGCT.Periodic
