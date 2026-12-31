module

public import QGCT.Catalog.PivotSpread

/-!
# Almost quadratically many disjoint implementations of arbitrary small requests

Using n main inputs, a common parity bit and a reserve for distinct
names gives n² implementations of the same request. Each pair shares
exactly the inputs and requested functions. Submodularity charges the
singleton or pool premium once for every extra implementation.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Pivot

variable {n : ℕ}

theorem omissions (hc : n^2 < 2^(m-(n+1))) (f : BooleanFunction m) :
    ∃ U : Finset (Fin m), U.card ≤ 5 ∧
      ∀ e : Fin (n+1) ↪ Fin m, (∀ i, e i ∉ U) → Deck.Good (frame e hc) f := by
  by_cases hr : Robust f
  · exact ⟨∅,by simp,fun e _ => Or.inl (spread_of_robust e hc hr)⟩
  unfold Robust at hr
  obtain ⟨U,hu⟩ := not_forall.mp hr
  obtain ⟨hs,hn⟩ := not_imp.mp hu
  obtain ⟨w,hw⟩ := not_forall.mp hn
  refine ⟨U,hs,fun e he => Or.inr (spread_of_avoiding e hc (w := w) he ?_)⟩
  intro x hx
  cases h : f x with
  | false => rfl
  | true => exact (hw ⟨x,hx,h⟩).elim

theorem frame_for (S : Pool m) (hn : n+1 + 5*S.ncard ≤ m) (hc : n^2 < 2^(m-(n+1))) :
    ∃ F : Deck.Frame m (Index n), Deck.Separate F ∧ ∀ f ∈ S, Deck.Good F f := by
  obtain ⟨U,hU,hu⟩ := Deck.omissions_union (F := fun e => frame e hc)
    (omissions hc) S.toFinset
  rw [← Set.ncard_eq_toFinset_card'] at hU
  obtain ⟨e,he⟩ := Deck.avoid (show n+1 + U.card ≤ m by omega)
  exact ⟨frame e hc,frame_separate e hc,fun f hf => hu e he f (Set.mem_toFinset.mpr hf)⟩

theorem packing (S : Pool m) (hn : n+1 + 5*S.ncard ≤ m)
    (hl : 1 < n^2) (hc : n^2 < 2^(m-(n+1))) :
    ∃ U : Index n → Pool m, Deck.Independent S U := by
  have : Nontrivial (Index n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [index_count]; exact hl)
  obtain ⟨F,he,hF⟩ := frame_for S hn hc
  exact Deck.libraries S F he hF

open QGCT.LinearRank (Rank GateBound)
open Sparse (outputs)

theorem penalty {p : Rank (BooleanFunction m)} {b : ℝ}
    (S : Pool m) (hn : n+1 + 5*S.ncard ≤ m)
    (hl : 1 < n^2) (hc : n^2 < 2^(m-(n+1)))
    (g : GateBound p b) (hf : p.value (inputs m) = 0) :
    (((n : ℝ)^2)-1) * (p.value S - (outputs S : ℝ)*b) ≤
      (poolCost (Set.univ : Pool m) : ℝ)*b - p.value Set.univ := by
  obtain ⟨A,hA⟩ := packing S hn hl hc
  have : Nonempty (Index n) := Fintype.card_pos_iff.mp (by rw [index_count]; omega)
  simpa only [index_count,Nat.cast_pow] using hA.penalty g hf

end Pivot

end QGCT.Catalog
