module

public import QGCT.Periodic.Optimality

/-!
# A bounded check for the short windows

The divisor estimate skips most conductors before any evaluation of the
Möbius function. The remaining finite arithmetic uses kernel reduction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset

def permitted : List ℕ := [1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 18, 19]

def ceiling (q : ℕ) : ℕ :=
  ∑ i ∈ range 19, if i+1 ∣ q then i+1 else 0

def valid (q : ℕ) : Prop :=
  6 * ceiling q ≤ q ∨ ∀ L ∈ permitted, extent q L ≤ (q.totient : ℤ)

instance (q : ℕ) : Decidable (valid q) := by unfold valid; infer_instance

set_option maxRecDepth 9000 in
set_option maxHeartbeats 8000000 in
theorem finite_check : ∀ i : Fin 1140, valid (i.val+1) := by decide +kernel

theorem extent_ceiling (q L : ℕ) (hl : L ≤ 19) : extent q L ≤ (ceiling q : ℤ) := by
  have h : extent q L ≤ ((∑ i ∈ range L, if i+1 ∣ q then i+1 else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    split_ifs with he
    · exact (part_bounds q (i+1)).2
    · simp [part,he]
  refine h.trans ?_
  apply Nat.cast_le.mpr
  exact sum_le_sum_of_subset (range_mono hl)

theorem short_nonnegative {q L : ℕ} (hq : 0 < q) (hL : L ∈ permitted) :
    extent q L ≤ Nat.totient q := by
  have hl : L ≤ 19 := (show ∀ i ∈ permitted, i ≤ 19 by decide +kernel) L hL
  have he : ceiling q ≤ 190 := calc
    _ ≤ ∑ i ∈ range 19, (i+1) := sum_le_sum fun i _ => by split_ifs <;> omega
    _ = _ := by decide +kernel
  have hb := extent_ceiling q L hl
  by_cases hh : 190 ≤ q.totient
  · omega
  have hc := conductor hq (by omega)
  have hv : valid q := by
    have hm := finite_check ⟨q-1,by omega⟩
    rwa [show (⟨q-1,by omega⟩ : Fin 1140).val + 1 = q from Nat.sub_add_cancel hq] at hm
  rcases hv with h|h
  · omega
  exact h L hL

theorem short_efficient {A : Type*} [Fintype A] (x : A → ℕ) {L : ℕ} (hL : L ∈ permitted) :
    Efficient x L := efficient_of_extents x (fun _ hq => short_nonnegative hq hL)

end QGCT.Periodic
