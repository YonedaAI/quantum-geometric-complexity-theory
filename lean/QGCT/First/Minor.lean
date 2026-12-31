module

public import QGCT.First.Second

/-!
# A three-by-three minor on the unmodified fixed SAT experiment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.First

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix

theorem rank_three (K : Type*) [Field K] {c m : ℕ}
    (hc : cutoff sat 4 ≤ c) (hm : 4 ≤ m) : 3 ≤ (grid sat c m K).rank := by
  have h0 : cutoff sat 0 < cutoff sat 2 := first_increase
  have h2 : cutoff sat 2 < cutoff sat 4 := second_increase
  let s : Finset ℕ := {cutoff sat 0,cutoff sat 2,cutoff sat 4}
  have hsub : s ⊆ seen sat c m := by
    intro a ha
    simp only [s,mem_insert,mem_singleton] at ha
    rw [mem_seen]
    rcases ha with rfl|rfl|rfl
    · exact ⟨⟨0,by omega,rfl⟩,by omega⟩
    · exact ⟨⟨2,by omega,rfl⟩,by omega⟩
    exact ⟨⟨4,hm,rfl⟩,hc⟩
  rw [grid_rank]
  have hcard : s.card = 3 := by simp [s,h0.ne,h2.ne,(h0.trans h2).ne]
  exact hcard ▸ card_le_card hsub

open Filter

theorem eventually_three (K : Type*) [Field K] :
    ∀ᶠ n : ℕ in atTop, 3 ≤ (grid sat n n K).rank := by
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (cutoff sat 4)] with n h4 hc
  exact rank_three K hc h4

theorem missed (c : ℕ) (hc : c < 2^161) : chance sat c 4 = 0 := by
  rw [zero_iff,←cutoff_le]
  exact (hc.trans_le four_lower).not_ge
end QGCT.First
