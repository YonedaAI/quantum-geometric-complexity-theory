module

public import QGCT.Quantum.SatFlowCascade

/-!
# Squared sensitivity, input reads and joint shared-gate information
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

def response (C : Circuit signature L 1) (e : BitString n → BitString L) :=
  fun x => C.eval interpretation (e x) 0

lemma contained (he : C.outputs 0 ∈ R) :
    boundary (response C e) A ⊆ boundary (record C e R) A := by
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_boundary.mp hz
  exact mem_boundary.mpr ⟨h₁,h₂,h₃,fun h => h₄ (congrFun h ⟨_,he⟩)⟩

lemma full_law (hp : Projection e) (R : Finset (Pins C)) (A : Finset (BitString n)) :
    Law (record C e R) A (∑ w ∈ R, cost C e R w) ∧
    info (record C e R) A ≤ R.card * A.card :=
  cascade hp Subset.rfl (fun _ hv hn => (hn hv).elim)

lemma entropy_nonneg {K : Type} (θ : BitString n → K) : 0 ≤ entropy θ :=
  div_nonneg (info_nonneg _ _) (by positivity)

lemma entropy_le (hp : Projection e) (R : Finset (Pins C)) :
    entropy (record C e R) ≤ R.card := by
  rw [entropy,div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  have h := (full_law hp R univ).2
  rw [card_univ,SatTrace.words,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

def sensitivity (f : BooleanFunction n) : ℝ := (boundary f univ).card / 2^n

theorem selected (hp : Projection e) (he : C.outputs 0 ∈ R) :
    sensitivity (response C e)^2 ≤
      (∑ w ∈ R, cost C e R w : ℕ) * entropy (record C e R) := by
  have h := (full_law hp R univ).1
  unfold Law at h
  rw [card_univ,SatTrace.words,Nat.cast_pow,Nat.cast_ofNat] at h
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (contained (e:=e) (A:=univ) he))
  rw [sensitivity,entropy,div_pow,div_le_iff₀ (by positivity : 0 < ((2:ℝ)^n)^2)]
  refine ((pow_le_pow_left₀ (by positivity) hs 2).trans h).trans_eq ?_
  field_simp

/-- For every possible choice of earlier observations, the unselected
fanout can be paid by expansion instead of joint information. -/
theorem exchange (hp : Projection e) (he : C.outputs 0 ∈ R)
    (hi : ∀ i, Wire.input i ∈ R → 1 ≤ uses C (.input i)) :
    sensitivity (response C e)^2 ≤
      ((reads C e + excess C e R : ℕ):ℝ) * entropy (record C e R) :=
  (selected hp he).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast charge (e:=e) he hi) (entropy_nonneg _))

/-- Full shared-gate entropy pays for all remaining reuse. The counted
positions are original input reads, with repeated occurrences counted. -/
theorem gate_entropy (hp : Projection e) (C : Circuit signature L 1) :
    sensitivity (response C e)^2 ≤ reads C e * entropy (record C e (roots C)) :=
  (selected hp (R:=roots C) (mem_insert_self _ _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast roots_cost C e) (entropy_nonneg _))

theorem gate_count (hp : Projection e) (C : Circuit signature L 1) :
    sensitivity (response C e)^2 ≤ reads C e * ((shared C).card + 1 : ℕ) := by
  have hs : entropy (record C e (roots C)) ≤ ((shared C).card + 1 : ℕ) :=
    (entropy_le hp _).trans (by exact_mod_cast roots_card C)
  exact (gate_entropy hp C).trans (mul_le_mul_of_nonneg_left hs (by positivity))

end QGCT.Quantum.SatFlow
