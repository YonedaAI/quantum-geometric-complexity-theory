module

public import QGCT.Quantum.SatFlowCondition

/-!
# The residual information law for arbitrary side information
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {I K : Type} [Fintype I] {Z : BitString n → I} {θ : BitString n → K}

def Determines (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R P : Finset (Pins C)) (Z : BitString n → I) :=
  ∀ w ∈ R, w ∉ P → ∀ x y, Z x = Z y → observe C e w x = observe C e w y

omit [Fintype I] in
lemma Determines.frozen (hz : Determines C e R P Z) (i : I) :
    Frozen C e R P (block Z i) := by
  intro w hw hp
  rcases (block Z i).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact ⟨false,by simp [h]⟩
  exact ⟨observe C e w x,fun y hy =>
    hz w hw hp y x ((mem_block.mp hy).trans (mem_block.mp hx).symm)⟩

omit [Fintype I] in
lemma laws_sum (Z : BitString n → I) (h : ∀ i, Law θ (block Z i) m) (s : Finset I) :
    (∑ i ∈ s, ((boundary θ (block Z i)).card:ℝ))^2 ≤
      m * (∑ i ∈ s, ((block Z i).card:ℝ)) * (∑ i ∈ s, info θ (block Z i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi,mul_add (m:ℝ)]
    exact sq_add (by positivity) (by positivity) (info_nonneg _ _)
      (sum_nonneg fun _ _ => info_nonneg _ _) (h i) ih

theorem residual_law (hp : Projection e) (hs : P ⊆ R) (hz : Determines C e R P Z) :
    internal (record C e R) Z ^ 2 ≤
      ((∑ w ∈ P, cost C e R w : ℕ):ℝ) * conditional (record C e R) Z ∧
    conditional (record C e R) Z ≤ P.card := by
  have h (i) := cascade hp hs (hz.frozen i)
  have hb := laws_sum Z (fun i => (h i).1) univ
  rw [sum_block] at hb
  constructor
  · rw [internal,conditional,div_pow,div_le_iff₀ (by positivity : 0 < ((2:ℝ)^n)^2)]
    exact hb.trans_eq (by field_simp)
  rw [conditional,div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  exact (sum_le_sum fun i _ => (h i).2).trans_eq (by rw [← mul_sum,sum_block])

/-- Even with arbitrary side information that determines every omitted
gate, all neighboring inputs it fails to separate must still pay for
conditional shared information and the remaining formula segments. -/
theorem conditional_law (hp : Projection e) (he : C.outputs 0 ∈ R)
    (hs : P ⊆ R) (hz : Determines C e R P Z) :
    (max 0 (sensitivity (response C e) - drift Z))^2 ≤
      ((∑ w ∈ P, cost C e R w : ℕ):ℝ) * conditional (record C e R) Z := by
  refine le_trans ?_ (residual_law hp hs hz).1
  apply pow_le_pow_left₀ (le_max_left _ _)
  refine max_le (internal_nonneg _ _) (sub_le_iff_le_add'.mpr ?_)
  refine le_trans ?_ (drift_split (record C e R) Z)
  unfold sensitivity drift
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (contained (e:=e) (A:=univ) he))) (by positivity)

theorem conditional_parity (hp : Projection e) (hc : response C e = parity n)
    (hs : P ⊆ roots C) (hz : Determines C e (roots C) P Z) :
    (max 0 ((n:ℝ) - drift Z))^2 ≤
      ((∑ w ∈ P, cost C e (roots C) w : ℕ):ℝ) * conditional (record C e (roots C)) Z := by
  have h := conditional_law hp (mem_insert_self _ _) hs hz
  rw [hc] at h
  exact (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub (parity_sensitivity n) le_rfl)) 2).trans h

end QGCT.Quantum.SatFlow
