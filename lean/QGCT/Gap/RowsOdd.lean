module

public import QGCT.Gap.RowsBatch

/-!
# The extra contribution from an odd last copy
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}
variable {N : ℕ}

theorem pay_one (hd : d < 2*q) :
    pay 1 q d = 4*(q:ℝ)+3-d := by
  have h : boost 1 (2*q) (2*q-d) = 2*q-d := by
    simpa [min_eq_right (Nat.sub_le (2*q) d)] using boost_odd 0 (2*q) (2*q-d)
  rw [pay,h,Nat.cast_sub hd.le]
  push_cast
  ring

theorem pay_two (hd : d < 2*q) :
    pay 2 q d = 2*(2*(q:ℝ)+3)+tested q d := by
  rw [pay,boost_two,Nat.cast_ofNat]
  unfold tested
  split
  · rw [min_eq_left (by omega)]; push_cast; rfl
  rw [min_eq_right (by omega),Nat.cast_mul,Nat.cast_sub hd.le]
  push_cast
  ring

theorem sum_pay_one (q : ℕ) : (∑ d ∈ range (2*q), pay 1 q d) = 6*(q:ℝ)^2+7*q := by
  have he : (∑ d ∈ range (2*q), pay 1 q d) = ∑ d ∈ range (2*q), (4*(q:ℝ)+3-d) :=
    sum_congr rfl fun _ hd => pay_one (mem_range.mp hd)
  rw [he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_index]
  push_cast
  ring

theorem sum_pay_two (q : ℕ) : (∑ d ∈ range (2*q), pay 2 q d) = 11*(q:ℝ)^2+13*q := by
  have he : (∑ d ∈ range (2*q), pay 2 q d) =
      ∑ d ∈ range (2*q), (2*(2*(q:ℝ)+3)+tested q d) :=
    sum_congr rfl fun _ hd => pay_two (mem_range.mp hd)
  rw [he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_tested]
  push_cast
  ring

theorem total_one (m k q : ℕ) :
    total 1 m k q = (residue m k q:ℝ)-1+k*((k:ℝ)-1)*(6*q^2+7*q) := by
  rw [total,sum_pay_one,Nat.cast_one,one_mul]

theorem total_two (m k q : ℕ) :
    total 2 m k q = 2*((residue m k q:ℝ)-1)+k*((k:ℝ)-1)*(11*q^2+13*q) := by
  rw [total,sum_pay_two,Nat.cast_ofNat]

theorem pay_odd (b q d : ℕ) : pay (2*b+1) q d = pay (2*b) q d + pay 1 q d := by
  have he : boost 1 (2*q) (2*q-d) = min (2*q) (2*q-d) := by
    simpa using boost_odd 0 (2*q) (2*q-d)
  simp only [pay,boost_odd,he,Nat.cast_add,Nat.cast_one]
  ring

theorem total_odd (b m k q : ℕ) :
    total (2*b+1) m k q = total (2*b) m k q + total 1 m k q := by
  simp only [total,pay_odd,Nat.cast_add,Nat.cast_one,sum_add_distrib]
  ring

theorem total_split (N m k q : ℕ) :
    total N m k q = total (2*(N/2)) m k q + (N%2:ℕ)*total 1 m k q := by
  rcases Nat.mod_two_eq_zero_or_one N with he|he
  · rw [he,Nat.cast_zero,zero_mul,add_zero,show 2*(N/2) = N by omega]
  rw [he,Nat.cast_one,one_mul,← total_odd,show 2*(N/2)+1 = N by omega]

end QGCT.Gap.Slices.Cut.Rows
