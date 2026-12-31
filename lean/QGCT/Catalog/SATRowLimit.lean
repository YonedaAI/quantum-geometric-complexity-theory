module

public import QGCT.Catalog.SATRowRate

/-!
# Uniform convergence to the robust row price

Across any sequence with a fixed upper bound on total input length
per constrained bit, the leading constant with respect to the forced
reading length is one.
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

namespace Rows

open Paired

open Filter Topology
variable {q t : ℕ}

def accurate (q a : ℕ) := 100*(q+1)^2 + Census.accurate (a+q)

theorem integer (a : ℕ) (hn : accurate q a ≤ d-t) (hm : span d p ≤ q*(d-t)) :
    let s := read d p t
    a*(s*s.size) ≤ a*cost d p t + s*s.size ∧
      a*cost d p t ≤ a*(s*s.size) + s*s.size := by
  unfold accurate at hn
  let s := read d p t
  let k := s.size
  let e := (k+3).size + (q.size+7)
  have hs : d-t ≤ s := by unfold s read distance; omega
  have hx : 100*(a+q+1)^2 ≤ k :=
    (Nat.lt_size.mpr ((Nat.le_add_left _ _).trans (hn.trans hs))).le
  have hk : k ≤ s := Nat.size_le.mpr Nat.lt_two_pow_self
  have hz : 100+38*a+q ≤ k := by nlinarith [Nat.zero_le (a*q)]
  have ha : a*e ≤ k := by
    have hg := Census.small_error k (a+q) hx
    have hq := Nat.size_le_size (show q ≤ k+3 by omega)
    have he : e ≤ 2*((k+3).size+7) := by unfold e; omega
    calc
      _ ≤ (a+q) * (2*((k+3).size+7)) := Nat.mul_le_mul (Nat.le_add_right _ _) he
      _ = 2*(a+q)*((k+3).size+7) := by ring
      _ ≤ k := hg
  obtain ⟨hl,hu⟩ := window (le_refl t) (by omega : 100*(q+1)^2 ≤ d-t) hm
  change s*(k-(k+3).size-(q.size+7)) ≤ cost d p t at hl
  change cost d p t ≤ (s+1)*(k+3) at hu
  change a*(s*k) ≤ a*cost d p t+s*k ∧ a*cost d p t ≤ a*(s*k)+s*k
  constructor
  · rw [Nat.sub_sub,Nat.mul_sub,Nat.sub_le_iff_le_add] at hl
    change s*k ≤ cost d p t + s*e at hl
    nlinarith only [Nat.mul_le_mul_left a hl,Nat.mul_le_mul_left s ha]
  have h₂ : cost d p t ≤ s*k + 5*s := by nlinarith only [hu,hk,show 3 ≤ s by omega]
  nlinarith only [Nat.mul_le_mul_left a h₂,Nat.mul_le_mul_left s (show 5*a ≤ k by omega)]

theorem robust_limit {d p t : ℕ → ℕ}
    (hn : Tendsto (fun n => d n - t n) atTop atTop)
    (hm : ∀ᶠ n in atTop, span (d n) (p n) ≤ q*(d n-t n)) :
    Tendsto (fun n => (cost (d n) (p n) (t n) : ℝ) /
      ((read (d n) (p n) (t n) : ℝ) * (read (d n) (p n) (t n)).size)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := exists_nat_one_div_lt hε
  filter_upwards [hn.eventually_ge_atTop (accurate q (a+1)),hm] with n hx hb
  obtain ⟨hl,hu⟩ := integer _ hx hb
  let s := read (d n) (p n) (t n)
  let z := cost (d n) (p n) (t n)
  have hs : 0 < s := by unfold s read distance; omega
  have hk : 0 < s.size := Nat.size_pos.mpr hs
  have hp : 0 < (s : ℝ) * s.size := by positivity
  have ha' : 0 < (a : ℝ)+1 := by positivity
  have hl' : ((a : ℝ)+1)*((s : ℝ)*s.size) ≤
      ((a : ℝ)+1)*z + (s : ℝ)*s.size := by exact_mod_cast hl
  have hu' : ((a : ℝ)+1)*z ≤
      ((a : ℝ)+1)*((s : ℝ)*s.size) + (s : ℝ)*s.size := by exact_mod_cast hu
  change dist ((z : ℝ) / ((s : ℝ)*s.size)) 1 < ε
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ ha
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    field_simp
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  field_simp
  linarith

end Rows

end QGCT.Catalog.Split
