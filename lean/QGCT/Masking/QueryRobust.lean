module

public import QGCT.Masking.QueryNeighborhood

/-!
# Robust false positives simultaneously for circuit size and submodular price

The comparison class can contain every translate or output complement
of a competitor near either threshold. The same missed table stays
beyond both thresholds under every correction within the radius.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise QGCT.Moments QGCT.Voting QGCT.Batch
open scoped Classical

namespace Coherent

variable {n m b k r s p : ℕ} {I : Type*} [Fintype I]

def HardBall (f : BooleanFunction n) (s p r : ℕ) : Prop :=
  ∀ (a : BitString n) (c : Bool) (u : BooleanFunction n), edits (Variant f a c) u ≤ r →
    s < size u ∧ (p:ℝ) < maximumPrice {u}

theorem variant_edits (f g : BooleanFunction n) (a : BitString n) (c : Bool) :
    edits (Variant f a c) g = edits f (Variant g a c) := by
  unfold edits
  apply Nat.cast_injective (R := ℝ)
  rw [← sum_boole,← sum_boole]
  apply Fintype.sum_equiv (Rigidity.translate a)
  intro x
  simp only [Variant,Rigidity.translate_apply,shift_twice]
  have h (u v w : Bool) : ((u ^^ w) ≠ v) ↔ u ≠ (v ^^ w) := by decide +revert
  simp only [h]

theorem both_count (hc : circuitBits n s ≤ k) (hp : classExponent n p ≤ k) :
    ({u : BooleanFunction n | Moments.Small s u} ∪ {u : BooleanFunction n | Cheap p u}).ncard
      ≤ 2^(k+1) := by
  apply (Set.ncard_union_le _ _).trans
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,pow_succ,Nat.mul_two]
  exact Nat.add_le_add ((small_card n s).trans (Nat.pow_le_pow_right (by decide) hc))
    ((class_card n p).trans (Nat.pow_le_pow_right (by decide) hp))

theorem Panel.robust (P : Panel n I) (g : BooleanFunction n)
    (hc : circuitBits n s ≤ k) (hp : classExponent n p ≤ k)
    (hk : n+1+(k+1)+(n+1)*r < b*m) (hb : 2^b*m ≤ 2^n)
    (hP : 16*m*P.budget < 2^n) :
    ∃ f, edits f g = m ∧ HardBall f s p r ∧ ∀ i,
      |(P.test i).accept g - (P.test i).accept f| < P.gap i := by
  have hd : Fintype.card (BitString n × Bool) ≤ 2^(n+1) := by
    rw [Fintype.card_prod,rows,Fintype.card_bool,pow_succ]
  obtain ⟨f,hf,hu,hi⟩ := P.blind_action g _ (fun j u => Variant u j.1 j.2)
    (both_count hc hp) hd hk hb hP
  refine ⟨f,hf,fun a c u he => ?_,hi⟩
  rw [variant_edits] at he
  have hh := hu (a,c) u he
  exact ⟨lt_of_not_ge (fun h => hh (Or.inl h)),lt_of_not_ge (fun h => hh (Or.inr h))⟩

end Coherent

end QGCT.Masking
