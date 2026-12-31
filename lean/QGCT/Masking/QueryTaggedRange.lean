module

public import QGCT.Masking.QueryTaggedLocal

/-!
# Uniform asymptotics for the edit size and its reciprocal density

The edit count need only dominate every polynomial while its density
tends to zero faster than every inverse polynomial. In the geometric
case the entropy lower bound is linear in the edit count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Tagged

variable {n m c d : ℕ} {M D T : ℕ → ℕ} {a : ℝ}

structure Interior (M : ℕ → ℕ) : Prop where
  many : ∀ P, PolynomiallyBounded P → ∀ᶠ n in atTop, P n ≤ M n
  thin : ∀ P, PolynomiallyBounded P → ∀ᶠ n in atTop, P n * M n ≤ 2^n

theorem geometric (ha : 1 < a) (hl : a < 2) : Interior (fun n => ⌊a^n⌋₊) := by
  constructor
  · intro P hp
    filter_upwards [growth_geometric hp ha] with n hn
    exact Nat.le_floor hn
  intro P hp
  filter_upwards [Dense.growth hp (by linarith : 0 < a) hl] with n hn
  have ht := (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ a^n))
    (Nat.cast_nonneg (α := ℝ) (P n))).trans hn
  exact_mod_cast ht

def depth (n m : ℕ) := n - Nat.clog 2 m

theorem depth_spec (hm : 0 < m) (h : 2*m ≤ 2^n) :
    0 < depth n m ∧ 2^depth n m*m ≤ 2^n := by
  have hn : 0 < n := by
    by_contra! hn
    rw [show n = 0 by omega,pow_zero] at h
    omega
  have hh : Nat.clog 2 m ≤ n-1 := by
    apply Nat.clog_le_of_le_pow
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← pow_succ',Nat.sub_add_cancel hn]
    exact h
  unfold depth
  refine ⟨by omega,?_⟩
  apply (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) m)).trans
  rw [← pow_add,Nat.sub_add_cancel (by omega : Nat.clog 2 m ≤ n)]

theorem depth_linear (ha : 1 < a) (hl : a < 2) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop, n ≤ C * depth n ⌊a^n⌋₊ := by
  have hp : 0 < a := by linarith
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div hp).mpr hl)
  have hc : 0 < C := by
    by_contra! h
    rw [show C = 0 by omega,pow_zero] at hC
    norm_num at hC
  rw [div_pow,lt_div_iff₀ (by positivity)] at hC
  refine ⟨C,hc,?_⟩
  filter_upwards [Dense.growth (D := fun _ => 2^C) (by fun_prop) (by positivity) hC] with n hn
  let m := ⌊a^n⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (one_le_pow₀ ha.le)
  have hh : (2:ℝ)^Nat.clog 2 m ≤ 2*a^n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ a^n))
      (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast Entropy.dyadic_upper hm
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh C)
    (by positivity : (0:ℝ) ≤ 2^n)
  have hu : (2:ℝ)^(n+Nat.clog 2 m*C) ≤ 2^(C*n) := by
    rw [pow_add,pow_mul,pow_mul]
    apply ht.trans
    rw [mul_pow,Dense.swapped a]
    push_cast at hn
    rw [mul_pow] at hn
    exact (le_of_eq (by ring)).trans hn
  have he := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hu
  change n ≤ C*(n-Nat.clog 2 m)
  rw [Nat.mul_sub,mul_comm C (Nat.clog 2 m)]
  omega

theorem level_linear {C : ℕ} (hn : 3 ≤ n) (h : n ≤ C * depth n m) :
    m < 8192*C*(level n (depth n m) m+1) := by
  let L := level n (depth n m) m
  have hh : depth n m*m < 4096*(n+3)*(L+1) :=
    Nat.lt_mul_div_succ _ (by omega)
  have hc : 0 < C := Nat.pos_of_ne_zero (by intro he;rw [he,zero_mul] at h;omega)
  have he : 4096*(n+3)*(L+1) ≤ 8192*n*(L+1) := Nat.mul_le_mul_right _ (by omega)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right m h)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (hh.trans_le he) hc).trans_eq (by unfold L;ring)

end Coherent.Tagged

end QGCT.Masking
