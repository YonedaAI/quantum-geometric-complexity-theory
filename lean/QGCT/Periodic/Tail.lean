module

public import QGCT.Periodic.Exchange

/-!
# Computing the dimensional defect from the large divisors

A conductor of the form 30j compresses every horizon from 5j to 6j−1.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset ArithmeticFunction

variable {L q j : ℕ}

theorem full_sum (hq : 0 < q) :
    (Nat.totient q : ℤ) = ∑ k ∈ q.divisors, moebius (q/k) * k := by
  rw [← primitive_zero hq]
  simp [primitive,block]

theorem partial_sum (hq : 0 < q) (L : ℕ) :
    extent q L = ∑ k ∈ q.divisors.filter (· ≤ L), moebius (q/k) * k := by
  have he : (Ico 1 (L+1)).filter (fun k => k ∣ q) = q.divisors.filter (· ≤ L) := by
    ext k
    rw [mem_filter,mem_filter,mem_Ico,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,hq.ne'⟩,Nat.le_of_lt_succ h.1.2⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hq,Nat.lt_succ_of_le h.2⟩,h.1.1⟩⟩
  rw [extent,← Nat.Ico_zero_eq_range,Finset.sum_Ico_add' (part q) 0 L 1,zero_add]
  unfold part
  rw [← sum_filter,he]

theorem tail (hq : 0 < q) (L : ℕ) :
    (Nat.totient q : ℤ) - extent q L =
      ∑ k ∈ q.divisors.filter (fun k => L*k < q), moebius k * (q/k : ℕ) := by
  rw [full_sum hq,partial_sum hq, sum_filter,← sum_sub_distrib]
  have ht : (∑ k ∈ q.divisors, (moebius (q/k) * k -
      (if k ≤ L then moebius (q/k) * k else 0 : ℤ))) =
      ∑ k ∈ q.divisors, if L < k then moebius (q/k) * k else 0 := by
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  rw [ht,← Nat.sum_divisorsAntidiagonal' (fun (a b : ℕ) => if L < b then moebius a * b else 0),
    Nat.sum_divisorsAntidiagonal (fun (a b : ℕ) => if L < b then moebius a * b else 0),sum_filter]
  refine sum_congr rfl fun k hk => ?_
  have hh : L < q/k ↔ L*k < q := by
    rw [← mul_lt_mul_iff_left₀ (Nat.pos_of_mem_divisors hk),Nat.div_mul_cancel
      (Nat.dvd_of_mem_divisors hk)]
  simp only [hh]

theorem saving_strip (hj : 0 < j) (ha : 5*j ≤ L) (hb : L < 6*j) :
    (Nat.totient (30*j) : ℤ) - extent (30*j) L = -(j : ℤ) := by
  rw [tail (by omega : 0 < 30*j)]
  let S := (Nat.divisors (30*j)).filter (fun k => L*k < 30*j)
  have hs : ({1,2,3,5} : Finset ℕ) ⊆ S := by
    intro k hk
    have hd : k ∣ 30 := by
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl <;> decide
    have he : k ≤ 5 := by simp only [mem_insert,mem_singleton] at hk; omega
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hd _,by omega⟩,
      lt_of_le_of_lt (Nat.mul_le_mul_left L he) (by omega)⟩
  rw [← sum_subset hs]
  · norm_num [show moebius 2 = -1 by decide +kernel,
      show moebius 3 = -1 by decide +kernel,show moebius 5 = -1 by decide +kernel]
    omega
  · intro k hk hn
    obtain ⟨hp,hl⟩ := mem_filter.mp hk
    have hpos := Nat.pos_of_mem_divisors hp
    have hlt : k < 6 := by
      by_contra! h
      have := Nat.mul_le_mul_left L h
      omega
    simp only [mem_insert,mem_singleton] at hn
    have hk4 : k = 4 := by omega
    rw [hk4,show moebius 4 = 0 by decide +kernel,zero_mul]

theorem conductor_strip (hj : 0 < j) (ha : 5*j ≤ L) : 30*j ∣ period L := by
  have h := Nat.lcm_dvd (Nat.lcm_dvd (dvd_period (by omega : 0 < 2*j) (by omega : 2*j ≤ L))
    (dvd_period (by omega : 0 < 3*j) (by omega : 3*j ≤ L))) (dvd_period (by omega : 0 < 5*j) ha)
  rw [Nat.lcm_mul_right,Nat.lcm_mul_right] at h
  exact h

end QGCT.Periodic
