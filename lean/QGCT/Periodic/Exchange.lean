module

public import QGCT.Periodic.Optimality

/-!
# Replacing cycles by a primitive component

For a growing trace sequence each length supplies a full cycle. This
absorbs every positive coefficient of one primitive character at once.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset ArithmeticFunction Matrix

variable {A : Type*} [Fintype A] {x : A → ℕ} {L q n d : ℕ}

/-- Multiplicity of a full k-cycle in the signed expansion. -/
def adjustment (q k : ℕ) : ℤ := if k ∣ q then moebius (q/k) else 0

def remainder (x : A → ℕ) (L q k : ℕ) :=
  ((necklaces x L k : ℤ) - adjustment q k).toNat

theorem remains (hx : ∃ i, 1 < x i) (hd : 0 < d) (hl : d ≤ L) :
    (remainder x L q d : ℤ) * d = points (rot x L) d - part q d := by
  have hs := supply hx hd hl
  have hm : adjustment q d ≤ 1 := by
    rw [adjustment]
    split_ifs
    · exact le_trans (le_abs_self _) abs_moebius_le_one
    exact zero_le_one
  rw [remainder,Int.toNat_of_nonneg (by omega),sub_mul,← Nat.cast_mul,necklace_points]
  simp [adjustment,part,ite_mul]

def revised (x : A → ℕ) (L q d : ℕ) : ℤ :=
  primitive q d + ∑ i : Fin L, (remainder x L q (i.val+1) : ℤ) * block (i.val+1) d

theorem assembly (x : A → ℕ) (hq : 0 < q) (hd : q ∣ n) (hp : period L ∣ n) :
    Realizes n (revised x L q) := by
  exact (Realizes.component hq hd).add (Realizes.sum (fun i : Fin L =>
    (Realizes.cycle (Nat.succ_pos i.val) ((dvd_period (Nat.succ_pos i.val) i.isLt).trans hp)).copies
      (remainder x L q (i.val+1))))

theorem revised_trace (hx : ∃ i, 1 < x i) (hq : 0 < q) (hd : 0 < d) (hl : d ≤ L) :
    revised x L q d = totals x d := by
  have he : (Ico 1 (L+1)).filter (fun k => k ∣ d) = d.divisors := by
    ext k
    rw [mem_filter,mem_Ico,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hd.ne'⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hd,Nat.lt_succ_of_le ((Nat.le_of_dvd hd h.1).trans hl)⟩,h.1⟩⟩
  rw [revised, Fin.sum_univ_eq_sum_range (fun i => (remainder x L q (i+1) : ℤ) * block (i+1) d),
    ← Nat.Ico_zero_eq_range,Finset.sum_Ico_add' (fun k => (remainder x L q k : ℤ) * block k d)]
  simp only [zero_add,block,mul_ite,mul_zero]
  rw [← sum_filter,he,parts hq hd,← sum_add_distrib,totals,← Nat.cast_sum,
    ← rotates_sum x L hd hl,Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [remains hx (Nat.pos_of_mem_divisors hk) ((Nat.le_of_dvd hd
    (Nat.dvd_of_mem_divisors hk)).trans hl),add_sub_cancel]

theorem revised_size (hx : ∃ i, 1 < x i) (hq : 0 < q) (L : ℕ) :
    revised x L q 0 = Nat.totient q + (Fintype.card (Space x L) : ℤ) - extent q L := by
  rw [revised, primitive_zero hq,
    Fin.sum_univ_eq_sum_range (fun i => (remainder x L q (i+1) : ℤ) * block (i+1) 0)]
  simp only [block,dvd_zero,ite_true]
  rw [add_sub_assoc,← points_card,Nat.cast_sum,extent,← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun i hi => remains hx (Nat.succ_pos _) (mem_range.mp hi))

end QGCT.Periodic
