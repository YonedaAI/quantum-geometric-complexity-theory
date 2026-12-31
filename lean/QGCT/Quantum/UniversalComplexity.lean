module

public import QGCT.Quantum.UniversalSupport

/-!
# Linear cost of universal observations compared with minimum circuit complexity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

open QGCT.Quantum.Echo

variable {C : Circuit signature n 1} {x y : BitString n}
    {A : Finset (Site C)} {a b : Site C}

/-- Even for a constant output, the stronger overlap property alone
requires at least n−1 gates. The universal extension has linear order. -/
lemma Overlap.length (h : Overlap p) : n ≤ k+1 := by
  by_contra! he
  have hc : (univ : Finset (Wire n k)).card = n+k := by
    rw [card_univ,Fintype.card_congr (Wire.equiv n k),Fintype.card_sum,
      Fintype.card_fin,Fintype.card_fin]
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show k+1 ≤ (univ : Finset (Wire n k)).card by omega)
  rcases (overlap_iff p).mp h S with e|e
  · have := e.card
    omega
  have ht := e.card
  rw [card_compl,← card_univ] at ht
  omega

theorem additive [NeZero n] (f : BooleanFunction n) :
    ∃ C : Circuit signature n 1, C.Computes interpretation (single f) ∧
      C.size ≤ complexity interpretation (single f)+rate*n ∧ Overlap C.program ∧
      UniversalCrossing C := by
  obtain ⟨D,hd,hs⟩ := exists_computes_size_eq_complexity (I:=interpretation) (f:=single f)
  obtain ⟨C,_,hc,he,ho,hx⟩ := preserve D
  exact ⟨C,he.computes hd,hs ▸ hc,ho,hx⟩

theorem live_complexity [NeZero n] (f : BooleanFunction n) :
    ∃ C : Circuit signature n 1, C.Computes interpretation (single f) ∧
      C.size ≤ 3*(complexity interpretation (single f)+rate*n) ∧ Live C ∧
      Overlap C.program ∧ UniversalCrossing C := by
  obtain ⟨D,hd,hs⟩ := exists_computes_size_eq_complexity (I:=interpretation) (f:=single f)
  obtain ⟨C,_,hc,he,hl,ho,hx⟩ := live_preserve D
  exact ⟨C,he.computes hd,hs ▸ hc,hl,ho,hx⟩


end QGCT.Quantum.Universal
