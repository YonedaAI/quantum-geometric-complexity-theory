module

public import QGCT.Masking.QueryDifference

/-!
# Leakage outside an almost isolated subcube

Small false-positive probabilities limit true-positive probabilities.
The same comparison member works for every experiment. The loss in
the bound is independent of the number of truth-table entries.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n t k : ℕ} {C : Finset (BooleanFunction n)} {g : BooleanFunction n}
  {S : Finset (BitString n)} {ε : ℝ}

theorem Pinned.leakage (hp : Pinned C g S) (hs : t + #S < 2^n)
    (E : Experiment n t) (hε : 0 ≤ ε) (h : ∀ f ∉ C, E.accept f ≤ ε) :
    E.accept g ≤ ((2:ℝ)^(t+1)-1)^2 * ε := by
  have hf := free_count S
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq (show t+1 ≤ #Sᶜ by omega)
  have hl : Real.sqrt (E.accept g) ≤ ((2:ℝ)^(t+1)-1) * Real.sqrt ε := by
    apply (E.anchor (S := D) (by omega) g).trans
    apply le_trans (b := ∑ _ ∈ D.powerset.erase ∅, Real.sqrt ε)
    · apply sum_le_sum
      intro T hT
      obtain ⟨hn,ht⟩ := mem_erase.mp hT
      exact Real.sqrt_le_sqrt (h _ (hp.outside ((mem_powerset.mp ht).trans hD) hn))
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (show ∅ ∈ D.powerset by simp),
      card_powerset,hd,Nat.cast_sub (show 1 ≤ (2:ℕ)^(t+1) from Nat.pow_pos (by decide))]
    push_cast
    exact le_rfl
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  rw [Real.sq_sqrt (show 0 ≤ E.accept g from (E.effect _).1),
    mul_pow,Real.sq_sqrt hε] at hu
  exact hu

/-- If a small class is accepted with probability bounded away from
zero everywhere, vanishing leakage forces almost the full table length. -/
theorem uniform_leakage (h₀ : C.Nonempty) (hC : #C ≤ 2^k) (hs : t + k < 2^n) :
    ∃ g ∈ C, ∀ (E : Experiment n t) (ε : ℝ), 0 ≤ ε →
      (∀ f ∉ C, E.accept f ≤ ε) → E.accept g ≤ ((2:ℝ)^(t+1)-1)^2 * ε := by
  obtain ⟨g,S,hp,hk⟩ := isolate h₀ hC
  exact ⟨g,hp.1,fun E _ => hp.leakage (by omega) E⟩

end Coherent

end QGCT.Masking
