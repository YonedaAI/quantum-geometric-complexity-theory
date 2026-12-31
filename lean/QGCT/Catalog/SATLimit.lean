module

public import QGCT.Catalog.SATCost

/-!
# The leading constant is one

The unrestricted one-sided price divided by input length times
the binary length of that input length converges to one. The
integer inequalities give explicit convergence thresholds.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Census

open Paired

open Filter Topology

theorem square (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ 2]; nlinarith

theorem small_error (a q : ℕ) (hk : 100*(q+1)^2 ≤ a) :
    2*q*((a+3).size+7) ≤ a := by
  let w := (a+3).size-1
  have ha : 100 ≤ a := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (q+1)^2)).trans hk
  have hb : 4 < (a+3).size := Nat.lt_size.mpr (by omega)
  have hw : 4 ≤ w := by unfold w; omega
  have hx : w^2 ≤ a+3 := (square w hw).trans
    (Nat.lt_size.mp (by unfold w; omega))
  have he : (a+3).size+7 = w+8 := by unfold w; omega
  rw [he]
  nlinarith [sq_nonneg ((w : ℤ) - 2*q)]

def accurate (q : ℕ) := 2^(100*(q+1)^2)

theorem integer (q : ℕ) (hm : accurate q ≤ m) :
    q*(m*m.size) ≤ q*cost m + m*m.size ∧
      q*cost m ≤ q*(m*m.size) + m*m.size := by
  let k := m.size
  let a := (k+3).size+7
  have hx : 100*(q+1)^2 ≤ k := (Nat.lt_size.mpr hm).le
  have hk : k ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hz : 100+38*q ≤ k := by nlinarith
  have ha : 2*q*a ≤ k := small_error k q hx
  have hb : m*k ≤ cost m + m*a + 19*k := by
    have hh := lower_cost m
    change (m-19)*(k-(k+3).size-7) ≤ cost m at hh
    rw [Nat.sub_sub] at hh
    have hu : (m-19)*(k-a) ≤ cost m := hh
    rw [Nat.mul_sub] at hu
    have hv := Nat.mul_le_mul_right a (Nat.sub_le m 19)
    have hw : (m-19)*k+19*k = m*k := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 19 ≤ m)]
    omega
  change q*(m*k) ≤ q*cost m + m*k ∧ q*cost m ≤ q*(m*k)+m*k
  constructor
  · have h₁ := Nat.mul_le_mul_left m ha
    have h₂ := Nat.mul_le_mul_right k (show 38*q ≤ m by omega)
    nlinarith only [h₁,h₂,Nat.mul_le_mul_left q hb]
  have h₁ : cost m ≤ (m+1)*(k+3) := upper_cost m
  have h₂ : cost m ≤ m*k + 5*m := by nlinarith only [h₁,hk,show 3 ≤ m by omega]
  nlinarith only [Nat.mul_le_mul_left q h₂,Nat.mul_le_mul_left m (show 5*q ≤ k by omega)]

theorem sharp :
    Tendsto (fun m : ℕ => (cost m : ℝ) / ((m : ℝ)*m.size)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (accurate (q+1))] with m hm
  obtain ⟨hl,hu⟩ := integer _ hm
  have hm' : 0 < m := (Nat.two_pow_pos _).trans_le hm
  have hk' : 0 < m.size := Nat.size_pos.mpr hm'
  have hp : 0 < (m : ℝ) * m.size := by positivity
  have hq' : 0 < (q : ℝ)+1 := by positivity
  have hl' : ((q : ℝ)+1)*((m : ℝ)*m.size) ≤
      ((q : ℝ)+1)*cost m + (m : ℝ)*m.size := by exact_mod_cast hl
  have hu' : ((q : ℝ)+1)*cost m ≤
      ((q : ℝ)+1)*((m : ℝ)*m.size) + (m : ℝ)*m.size := by exact_mod_cast hu
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hq
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    field_simp
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  field_simp
  linarith

end Census

end QGCT.Catalog.Split
