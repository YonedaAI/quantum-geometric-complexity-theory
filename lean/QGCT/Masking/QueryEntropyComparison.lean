module

public import QGCT.Masking.QueryEntropyResolution

/-!
# Classical and coherent one-sided circuit certification

Minimize the cost to accept any nonempty subproperty of the hard
side. The classical cost is the smallest positive certificate of
any such subproperty. The coherent cost counts queries with positive
acceptance somewhere and zero acceptance on all small circuits.
The ratio has order d = 1 + ⌈log₂(2^n/B)⌉.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting Filter Cslib.QueryComplexity
open scoped Classical

namespace Coherent.Entropy

open Interpolation (bits)

variable {n N s C : ℕ} (e : BitString n ≃ Fin N)

def classicalBudgets (e : BitString n ≃ Fin N) (s : ℕ) : Set ℕ :=
  {q | ∃ (R : BooleanFunction N) (x : BitString N), R x = true ∧
    Table.Excludes e s R ∧ certificateComplexityAt R x ≤ q}

def coherentBudgets (n s : ℕ) : Set ℕ :=
  {q | ∃ E : Experiment n q, (∃ g, 0 < E.accept g) ∧
    ∀ f, Moments.size f ≤ s → E.accept f = 0}

def classicalCost (e : BitString n ≃ Fin N) (s : ℕ) := sInf (classicalBudgets e s)

def coherentCost (n s : ℕ) := sInf (coherentBudgets n s)

theorem classical_test (hu : bits n s < 2^n) : bits n s + 1 ∈ classicalBudgets e s := by
  obtain ⟨R,g,hg,hR,_,hc,_⟩ := Table.hard_cylinder e hu
  exact ⟨R,_,hg,hR,hc⟩

theorem coherent_test (hn : 16 ≤ n) (hs : n+1 ≤ s) (hu : bits n s < 2^n) :
    calls n s ∈ coherentBudgets n s := by
  have hab : 0 < dist (0:ℝ) 1 := dist_pos.mpr zero_ne_one
  obtain ⟨E,he,hh⟩ := positive (resolves hab hn hs hu.le) (saving_pos hn hs hu)
  exact ⟨E,he,fun f hf => hh f ((Table.in_circuits f).mpr hf)⟩

structure Comparison (e : BitString n ≃ Fin N) (s C : ℕ) : Prop where
  classicalLower : bits n s + 1 < C * classicalCost e s
  classicalUpper : classicalCost e s ≤ bits n s + 1
  coherentLower : bits n s < C * gap n s * coherentCost n s
  coherentUpper : gap n s * coherentCost n s ≤ 5 * bits n s

theorem Comparison.ratio (h : Comparison e s C) :
    classicalCost e s ≤ C * gap n s * coherentCost n s ∧
    gap n s * coherentCost n s ≤ 5*C*classicalCost e s := by
  refine ⟨h.classicalUpper.trans h.coherentLower,h.coherentUpper.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans h.classicalLower.le)

theorem sharp : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s, 90*n ≤ s → bits n s < 2^n →
    ∀ N, ∀ e : BitString n ≃ Fin N, Comparison e s C := by
  obtain ⟨A,hA,ha⟩ := Table.hard_cost
  obtain ⟨B,_,hb⟩ := orders (dist_pos.mpr (show (0:ℝ) ≠ 1 from zero_ne_one))
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left ..),?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 16] with n h₁ h₂ hn
  intro s hs hu N e
  have hv : n+1 ≤ s := by omega
  have hc := classical_test e hu
  have hq := coherent_test hn hv hu
  have hcl : classicalCost e s ∈ classicalBudgets e s := Nat.sInf_mem ⟨_,hc⟩
  have hco : coherentCost n s ∈ coherentBudgets n s := Nat.sInf_mem ⟨_,hq⟩
  obtain ⟨R,x,hx,hR,hr⟩ := hcl
  obtain ⟨E,he,he'⟩ := hco
  have ht := (h₁ s hs N e R hR x hx).signs
  have hE := (h₂ s (by omega) hu.le).lower _ E he he'
  exact ⟨ht.trans_le (Nat.mul_le_mul (le_max_left ..) hr),Nat.sInf_le hc,
    hE.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..))),
    (Nat.mul_le_mul_left _ (Nat.sInf_le hq)).trans (calls_bounds hn hv hu.le).2⟩

end Coherent.Entropy

end QGCT.Masking
