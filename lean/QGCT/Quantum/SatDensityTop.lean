module

public import QGCT.Quantum.SatDensityCode
public import QGCT.Quantum.SatDensityCut

/-!
# An inverse polynomial proportion of all attainable supports

The argument does not require an external hardness theorem. A single
missing interior position is enough, independently of the gate count.
The support count ignores multiplicity, sign and order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {L P Q : ℕ}
variable {σ : Signature} {C : Circuit σ L 1}

/-- All exact unit encodings, including both truth values. -/
def unitKeys (L : ℕ) : Finset (Finset ℕ) :=
  (univ.filter (@Valid L)).image keys

lemma units_budget (L : ℕ) : unitKeys L ⊆ budgetSets L := by
  intro T hT
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
  exact mem_budgetSets.mpr (valid_weight (mem_filter.mp hx).2)

lemma mistakes_units (C : Circuit σ L 1) (B : Interpretation σ Bool) :
    (wrong C B).image keys ⊆ unitKeys L := by
  apply image_mono
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩

lemma trim (hL : 431 ≤ L) : (budgetSets L).card ≤
    (budgetSets (L-420)).card * 2^108 * (32*(L+19)^3) := by
  have h := budget_cut (n:=L) (P:=L-420) (Q:=438) (by omega) (by omega) (by omega)
  rw [show L-420+438+1 = L+19 by omega] at h
  have hb : (budgetSets 438).card ≤ 2^108 := budgetSets_quarter 438
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb))

/-- If one interior position is unused, the logarithms of the full
unit support count and of the error width differ by at most O(log L). -/
theorem unread_density (hL : 431 ≤ L) (hp : 201 ≤ P) (hq : 201 ≤ Q)
    (he : L = P+22+Q) (hi : ∀ i ∈ C.inputSupport, i.val ≠ P+7) (B : Interpretation σ Bool) :
    (budgetSets L).card ≤ 2^118 * (L+19)^3 * (L+1)^4 * errorWidth C B := by
  calc
    _ ≤ (budgetSets (L-420)).card * 2^108 * (32*(L+19)^3) := trim hL
    _ ≤ ((L+1)*errorWidth C B * (32*(L+1)^3)) * 2^108 * (32*(L+19)^3) := by
      have hb := (interior_cut hp hq he hi B).trans
        (Nat.mul_le_mul_right _ (support_layer C B))
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by ring

/-- In particular, a constant gate deficit forces an inverse-polynomial
proportion of all unit supports to occur in an antichain of mistakes. -/
theorem unit_density (hf : C.FanInAtMost 2) (hL : 431 ≤ L)
    (hs : C.size + 426 ≤ L) (B : Interpretation σ Bool) :
    (unitKeys L).card ≤ 2^118 * (L+19)^3 * (L+1)^4 * errorWidth C B := by
  obtain ⟨P,Q,hp,hq,he,hi⟩ := missing_sign (n:=201) hf hs
  exact (card_le_card (units_budget L)).trans (unread_density hL hp hq he hi B)

end QGCT.Quantum.SatEntropy
