module

public import QGCT.Masking.QueryWitnessDual
public import QGCT.Masking.QuerySupport

/-!
# Exact pointwise query duality

Fix a target table outside a forbidden class. The least one-sided
query budgets against that class and against its complement with
the target removed sum to the truth-table length.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Witness

variable {n t r : ℕ} {F : Finset (BooleanFunction n)} {x : BooleanFunction n}

theorem exhaustive (hx : x ∉ F) : Possible F x (2^n) := by
  refine polynomial_possible (expansion_full (fun f => if f = x then 1 else 0))
    ⟨by simp,fun f hf => ?_⟩
  exact ite_eq_right (show f ≠ x from fun e => hx (e ▸ hf))

theorem Possible.mono (h : Possible F x t) (ht : t ≤ r) : Possible F x r := by
  obtain ⟨p,hp,hx⟩ := h.polynomial
  exact polynomial_possible (expansion_of_high_zero fun _ hs => hp.vanishes _ (ht.trans_lt hs)) hx

def queries (F : Finset (BooleanFunction n)) (x : BooleanFunction n) :=
  sInf {q | Possible F x q}

theorem minimum (hx : x ∉ F) : Possible F x (queries F x) :=
  Nat.sInf_mem (s := {q | Possible F x q}) ⟨_,exhaustive hx⟩

theorem Possible.lower (h : Possible F x t) : queries F x ≤ t :=
  Nat.sInf_le (s := {q | Possible F x q}) h

theorem queries_iff (hx : x ∉ F) : queries F x ≤ t ↔ Possible F x t :=
  ⟨fun h => (minimum hx).mono h,Possible.lower⟩

theorem duality (hx : x ∉ F) :
    queries F x + queries (opposite F x) x = 2^n := by
  have hz : x ∉ opposite F x := by simp [opposite]
  refine le_antisymm ?_ (exclusive (minimum hx) (minimum hz))
  rcases Nat.eq_zero_or_pos (queries F x) with h|h
  · rw [h,zero_add]
    exact (exhaustive hz).lower
  have hu := (exhaustive hx).lower
  have ht : ¬ Possible F x (queries F x-1) :=
    fun hh => (Nat.sub_lt h Nat.one_pos).not_ge hh.lower
  have hh := (reflected hx (by omega : 2^n ≤ queries F x-1+(2^n-queries F x)+1) ht).lower
  omega

theorem required_class (hx : x ∉ F) : 2^queries F x ≤ #F+1 := by
  have hz : x ∉ opposite F x := by simp [opposite]
  obtain ⟨E,he,hf⟩ := minimum hz
  have hh : 2^(2^n) ≤ 2^queries (opposite F x) x * #(insert x F) := by
    have hi := E.large_support (ε := 0) le_rfl (by rwa [mul_zero] : _ < E.accept x)
    apply hi.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro f hu
    by_contra h
    have hn := not_or.mp (mt mem_insert.mpr h)
    exact (mem_filter.mp hu).2.ne' (hf _ (mem_filter.mpr ⟨mem_univ _,hn⟩))
  rw [card_insert_of_notMem hx,← duality hx,pow_add,mul_comm] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

theorem sparse_upper (hx : x ∉ F) {k : ℕ} (hc : #F+1 ≤ 2^k) : queries F x ≤ k := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((required_class hx).trans hc)

end Coherent.Witness

end QGCT.Masking
