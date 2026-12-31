module

public import QGCT.Lacunary.Rigidity
public import QGCT.Control.Meter

/-!
# Factorial spacing with an exactly preserved initial segment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

open QGCT.Spectral QGCT.Comparison QGCT.Torsion
namespace QGCT.Lacunary

variable (M n j : ℕ)

def gap (M j : ℕ) := if j < M then j+1 else (j+1).factorial
def base (M j : ℕ) : ℝ := (1/2:ℝ) ^ gap M j

theorem gap_le : gap M j ≤ (j+1).factorial := by
  unfold gap
  split
  · exact Nat.self_le_factorial _
  exact le_rfl

theorem le_gap : j+1 ≤ gap M j := by
  unfold gap
  split
  · exact le_rfl
  exact Nat.self_le_factorial _

theorem base_pos : 0 < base M j := by unfold base; positivity

theorem base_le : base M j ≤ mass j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_gap M j)

theorem summable : Summable (base M) :=
  Summable.of_nonneg_of_le (fun _ => (base_pos _ _).le) (base_le M) normalized.summable

theorem base_zero : Tendsto (base M) atTop (𝓝 0) :=
  (summable M).tendsto_atTop_zero

theorem successor (n j : ℕ) : (n+1).factorial+j ≤ (j+n+1).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j+1+n+1 = (j+n+1)+1 by omega,Nat.factorial_succ (j+n+1)]
    have ht := Nat.le_mul_of_pos_left (j+n+1).factorial (show 0 < j+n+1 by omega)
    have hp := Nat.factorial_pos (j+n+1)
    rw [add_mul,one_mul]
    omega

theorem sparse_bound (hn : M ≤ n) :
    base M (j+n) ≤ (1/2:ℝ)^j * ((1/2:ℝ)^(n+1).factorial) := by
  rw [base,gap,ite_eq_right (by omega),← pow_add,add_comm j (n+1).factorial]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (successor n j)

theorem tail_fast {f : ℕ → ℝ} {x : ℝ} (h : HasSum f x)
    (hp : ∀ j, 0 ≤ f j) (hu : ∀ j, f j ≤ base M j) :
    Fast speed (fun n => ∑ j ∈ range n, f j) x := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  have ht := (hasSum_nat_add_iff' n).mpr h
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_right ((1/2:ℝ)^(n+1).factorial)
  have he := hasSum_le (fun j => (hu (j+n)).trans (sparse_bound M n j hn)) ht hg
  have hs := ht.nonneg (fun _ => hp _)
  rw [abs_sub_comm,abs_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
  rw [speed,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← mul_pow]
  norm_num

theorem clears_base (hj : j < n) : Clears (2^n.factorial) (base M j) := by
  apply Clears.raise (m := 2^gap M j)
  · refine ⟨1,?_⟩
    rw [Nat.cast_pow,Nat.cast_ofNat,base,← mul_pow]
    norm_num
  exact pow_dvd_pow 2 ((gap_le M j).trans (Nat.factorial_le hj))

end QGCT.Lacunary
