module

public import QGCT.Quantum.ResidualTriples

/-!
# Repeated ordinary charges preserve the exposure bound
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop}
    (D : Frame C A π)

def population := D.live.card + D.active.card

def remainder := D.thin.card + D.candidates.card

def radius (K : ℕ) : ℕ → ℕ → ℕ
  | 0, P => P
  | k+1, P => radius K k (P+K+K*(P+K))

lemma radius_le (K k P : ℕ) : P ≤ radius K k P := by
  induction k generalizing P with
  | zero => exact le_rfl
  | succ k ih =>
    rw [radius]
    exact le_trans (by omega) (ih _)

lemma round (hk : D.bounded K) (hb : D.Bound P) :
    ∃ F : Frame C A π, F.binary.card + 3*D.active.card ≤ D.binary.card + 3*F.active.card ∧
      F.bounded K ∧ F.Bound (P+K+K*(P+K)) ∧
      D.remainder + 15*F.population ≤ 15*D.population + 1 := by
  obtain ⟨T,hT,hsep,ht⟩ := D.thin_pack (D.thin.erase D.out) (erase_subset _ _)
  obtain ⟨S,hS,z,hs,hdrop⟩ := D.triple_pack
  have hthin : D.thin.card ≤ 3*T.card + 1 := by
    by_cases ho : D.out ∈ D.thin
    · rw [card_erase_of_mem ho] at ht
      omega
    rw [erase_eq_of_notMem ho] at ht
    omega
  by_cases h : S.card ≤ T.card
  · let F := (D.passThrough hsep).apply
    have hl : F.live.card + T.card = D.live.card :=
      D.bypass_live hsep (fun h' => (mem_erase.mp (hT h')).1 rfl)
    have ha : F.active = D.active := rfl
    have hc : F.binary.card ≤ D.binary.card := card_le_card (Update.binary _)
    refine ⟨F,?_,Update.bounded _ hk,fun g => (D.bypass_bound hsep hk hb g).trans (by rw [Nat.mul_add];omega),?_⟩
    · rw [ha]
      omega
    unfold remainder population
    rw [ha]
    omega
  let F := D.simplify hS z
  have hc : F.binary.card + 3*S.card ≤ D.binary.card := hdrop hS
  have ha : F.active.card + S.card = D.active.card := card_sdiff_add_card_eq_card hS
  have hl : F.live.card ≤ D.live.card := card_le_card sdiff_subset
  refine ⟨F,?_,D.simplify_bounded hS z hk,D.simplify_bound hS z hk hb,?_⟩
  · omega
  unfold remainder population
  omega

theorem stop (hk : D.bounded K) (hb : D.Bound P) (k : ℕ) :
    ∃ F : Frame C A π, F.binary.card + 3*D.active.card ≤ D.binary.card + 3*F.active.card ∧
      F.bounded K ∧ F.Bound (radius K k P) ∧
      k*F.remainder ≤ 15*D.population + k := by
  induction k generalizing P D with
  | zero => exact ⟨D,le_rfl,hk,hb,by simp⟩
  | succ k ih =>
    obtain ⟨E,he,heK,he',h₁⟩ := D.round hk hb
    obtain ⟨F,hf,hfK,hf',h₂⟩ := ih E heK he'
    by_cases h : D.remainder ≤ F.remainder
    · refine ⟨D,le_rfl,hk,fun g => (hb g).trans (radius_le _ _ _),?_⟩
      have := Nat.mul_le_mul_left k h
      rw [Nat.succ_mul]
      omega
    refine ⟨F,by omega,hfK,hf',?_⟩
    rw [Nat.succ_mul]
    omega

end Frame

end QGCT.Quantum.Residual
