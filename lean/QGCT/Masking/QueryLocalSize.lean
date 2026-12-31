module

public import QGCT.Masking.QueryLocalColumns

/-!
# Rank bounds and atom counts before local decoding

A tuple of c rows contributes at most c(n+1) extra bits. This is
uniform in the closed place whenever c(n+1) is at most the circuit
budget. The weighted summary need only match the raw local data.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.PlaceGram

open Witness Fingerprint Leading

variable {n p r q s c : ℕ} {ι : Type*} [Fintype ι]
    {R : BooleanFunction n → ι → BooleanFunction n} {D : Data n q}

theorem Realizes.card (h : Realizes R c D) (hi : Fintype.card ι ≤ 2^(n+1))
    (hc : c*(n+1) ≤ s) (F : Finset (BooleanFunction n)) :
    (Witness.gram D F).rank ≤ #F*2^s := by
  apply (h.upper F).trans
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_left hi _).trans
  rw [← pow_mul,mul_comm (n+1)]
  exact Nat.pow_le_pow_right (by decide) hc

theorem Realizes.circuit (h : Realizes R c D) (hi : Fintype.card ι ≤ 2^(n+1))
    (hc : c*(n+1) ≤ s) (hn : n+1 ≤ s) (hs : 2^p ≤ s) (hu : s < 2^(p+1)) :
    (Witness.gram D (Table.circuits n s)).rank ≤ 2^((p+15)*s) := by
  have hh : Table.circuits n s ⊆ cloud (Table.circuits n s) := fun _ hf => own_cloud hf
  apply (h.card hi hc _).trans
  apply (Nat.mul_le_mul_right _ ((card_le_card hh).trans (Leading.count hn hs hu))).trans
  rw [← pow_add,show (p+14)*s+s = (p+15)*s by ring]

theorem Realizes.summary (h : Realizes R c D) (hi : Fintype.card ι ≤ 2^(n+1))
    (hc : c*(n+1) ≤ s) {F G : Finset (BooleanFunction n)} {w : BooleanFunction n → ℂ}
    (hw : Cubature D F G w) :
    (Witness.gram D F).rank ≤ #G*2^s :=
  (h.dominates hw).trans (h.card hi hc G)

end Coherent.PlaceGram

end QGCT.Masking
