module

public import QGCT.Masking.QueryPairsRank

/-!
# Exact saturation before the linear order

With any positive cycle count, including even counts where single
traces forget signs, the raw Gram matrix is full at order q if
q < n and every indicator of weight at most q is present.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness Fingerprint PlaceGram Leading

variable {n q c s : ℕ} {F : Finset (BooleanFunction n)}
  {ι : Type*} [Fintype ι] {R : BooleanFunction n → ι → BooleanFunction n}
  {D : Data n q}

theorem Covers.original (h : Covers F q) : (matrix F q).rank = #(masks n q) := by
  have he : Faces (fun f => f ∈ F) q := by
    intro S hS
    refine ⟨fun _ => false,fun f hf => ?_⟩
    let T := S.filter (fun x => f x)
    have hh : Entropy.table T = f := by
      funext x
      by_cases hx : x ∈ S
      · simp [Entropy.table,T,hx]
      simp [Entropy.table,T,hx,hf x hx]
    rw [← hh]
    exact h T ((card_filter_le ..).trans hS)
  apply blocked_full
  rintro x ⟨E,hx,hE⟩
  have hh := E.face_bound he (ε := 0) le_rfl (fun f hf => (hE f (own_cloud hf)).le) x
  exact hx.not_ge (by simpa using hh)

theorem full_of_contains (hc : Contains R c) (h : Realizes R c D) (hF : Covers F q) :
    (Witness.gram D F).rank = #(masks n q) := by
  apply ((Witness.gram D F).rank_le_card_width.trans_eq (Fintype.card_coe _)).antisymm
  exact hF.original.symm.trans_le (hc.lower h F)

theorem full (hn : q < n) (ha : Available R) (h : Realizes R c D)
    (hc : 0 < c) (hF : Covers F q) : (Witness.gram D F).rank = #(masks n q) := by
  apply ((Witness.gram D F).rank_le_card_width.trans_eq (Fintype.card_coe _)).antisymm
  apply le_trans _ (ha.rank h F)
  rcases Nat.even_or_odd c with he|ho
  · rw [(power_realized n c q).rank]
    exact (derivative_rank hn hF).symm.trans_le (derivative_columns hc he F q)
  exact (full_of_contains (ordinary_contains ho) (power_realized n c q) hF).ge

theorem circuit_full (hn : q < n) (ha : Available R) (h : Realizes R c D)
    (hc : 0 < c) (hs : Sparse n s q) :
    (Witness.gram D (Table.circuits n s)).rank = #(masks n q) :=
  full hn ha h hc (fun S hS => (Table.in_circuits _).mpr (hs S hS))

end Coherent.Pairs

end QGCT.Masking
