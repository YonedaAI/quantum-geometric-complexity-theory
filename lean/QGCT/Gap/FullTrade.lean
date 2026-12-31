module

public import QGCT.Gap.FullConstruction

/-!
# The binary-gate and inversion tradeoff at parity

An optimal binary count forces at least n−1 negations. Every
negation saved below that threshold requires a compensating
binary gate. Consequently the whole price range from free
negation up to equal gate weights has an exact optimum.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k : ℕ} {p : Program signature n k}

theorem binary_program (hp : parity n ∈ available interpretation p) :
    3*(n-1) ≤ p.cost Branch.binary := by
  have hr := (weighted_program_run Branch.binary p).trans (weighted_discard_run _
    (Set.singleton_subset_iff.mpr hp))
  have hh : Branch.binCost {parity n} 1 ≤ p.cost Branch.binary := by
    simpa only [Branch.binCost,one_mul,add_zero] using cost_le (hr.smul 1)
  have := Branch.parity_linear n Nat.one_pos
  omega

theorem paid_eq (p : Program signature n k) :
    p.cost paid = p.cost Branch.binary + p.cost notCost := by
  induction p with
  | empty => rfl
  | gate _ _ ih =>
    rw [Program.cost_gate,Program.cost_gate,Program.cost_gate,ih,paid]
    omega

theorem combined_program (hp : parity n ∈ available interpretation p) :
    4*(n-1) ≤ p.cost Branch.binary + p.cost notCost := by
  rw [← paid_eq]
  exact program_lower (fun i x => by simp [parity_update_not]) p hp

theorem inversion_trade (hp : parity n ∈ available interpretation p) :
    3*(n-1)+(n-1-p.cost notCost) ≤ p.cost Branch.binary := by
  have := combined_program hp
  have := binary_program hp
  omega

theorem optimal_binary_needs (hp : parity n ∈ available interpretation p)
    (he : p.cost Branch.binary = 3*(n-1)) : n-1 ≤ p.cost notCost := by
  have := combined_program hp
  omega

theorem optimum_inversions_need (hp : parity n ∈ available interpretation p)
    (he : p.cost notCost = Nat.clog 2 (n/2+1)) :
    4*(n-1)-Nat.clog 2 (n/2+1) ≤ p.cost Branch.binary := by
  have := combined_program hp
  omega

theorem weighted_lower (hp : parity n ∈ available interpretation p)
    {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    (3*a+b)*((n-1:ℕ):ℝ) ≤ a*(p.cost Branch.binary:ℝ) + b*(p.cost notCost:ℝ) := by
  have h₁ : 3*((n-1:ℕ):ℝ) ≤ (p.cost Branch.binary:ℝ) := by exact_mod_cast binary_program hp
  have h₂ : 4*((n-1:ℕ):ℝ) ≤ (p.cost Branch.binary:ℝ)+(p.cost notCost:ℝ) := by
    exact_mod_cast combined_program hp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha),mul_le_mul_of_nonneg_left h₂ hb]

def costs (n : ℕ) (a b : ℝ) : Set ℝ :=
  {r | ∃ k, ∃ p : Program signature n k, parity n ∈ available interpretation p ∧
    r = a*(p.cost Branch.binary:ℝ) + b*(p.cost notCost:ℝ)}

theorem weighted_exact (hn : 0 < n) {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    IsLeast (costs n a b) ((3*a+b)*((n-1:ℕ):ℝ)) := by
  constructor
  · obtain ⟨p,hp,he⟩ := parity_program hn
    refine ⟨_,p,hp,?_⟩
    rw [he,he,show pairPrice Branch.binary = 3 by rfl,show pairPrice notCost = 1 by rfl]
    push_cast
    ring
  rintro _ ⟨_,_,hp,rfl⟩
  exact weighted_lower hp hb ha

theorem binary_exact (hn : 0 < n) : Branch.binCost {parity n} 1 = 3*(n-1) := by
  apply le_antisymm _ (by have := Branch.parity_linear n Nat.one_pos; omega)
  obtain ⟨p,hp,he⟩ := parity_program hn
  have hr := (weighted_program_run Branch.binary p).trans (weighted_discard_run _
    (Set.singleton_subset_iff.mpr hp))
  simpa only [Branch.binCost,one_mul,add_zero,he,show pairPrice Branch.binary = 3 by rfl] using
    cost_le (hr.smul 1)

end QGCT.Gap.Slices.Full
