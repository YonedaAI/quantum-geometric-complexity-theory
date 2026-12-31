module

public import QGCT.Quantum.SatFlowLayer

/-!
# Counting the occurrences of individual projected bits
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

open Function

variable {π : Fin k ↪ Fin n} {j : Fin n}

def price (C : Circuit signature L 1) (e : BitString n → BitString L) (j : Fin n) :=
  ∑ i, if ∀ x, e x i = x j then uses C (.input i) else 0

lemma same_bit {i j : Fin n} (h : ∀ x : BitString n, x i = x j) : i = j := by
  have he := h (fun k => decide (i = k))
  simpa using he

lemma variable_cost {i : Fin L} (h : ∀ x, e x i = x j) : inputCost e i = 1 := by
  unfold inputCost
  split
  · rename_i he
    obtain ⟨c,hc⟩ := he
    have h₀ := (h (fun _ => false)).symm.trans (hc _)
    have h₁ := (h (fun _ => true)).symm.trans (hc _)
    exact (Bool.false_ne_true (h₀.trans h₁.symm)).elim
  rfl

lemma price_total (C : Circuit signature L 1) (e : BitString n → BitString L) :
    ∑ j, price C e j ≤ reads C e := by
  unfold price reads
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases h : ∃ j, ∀ x, e x i = x j
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single j,ite_eq_left hj,variable_cost hj,Nat.mul_one]
    · intro k _ hne
      exact ite_eq_right fun hk => hne (same_bit fun x => (hk x).symm.trans (hj x))
    simp
  push Not at h
  have ht (j) : ¬∀ x, e x i = x j := by push Not;exact h j
  simp [ht]

/-- Leave the indicated coordinates free and fix all other coordinates
to an arbitrary background. -/
def restrictTo (π : Fin k ↪ Fin n) (x : BitString n) (u : BitString k) :=
  extend π u x

@[simp] lemma restrict_in (π : Fin k ↪ Fin n) (x : BitString n) (u : BitString k) (i : Fin k) :
    restrictTo π x u (π i) = u i := π.injective.extend_apply _ _ _

lemma restrict_out (h : ¬∃ i, π i = j) (x : BitString n) (u : BitString k) :
    restrictTo π x u j = x j := extend_apply' _ _ _ h

lemma restrict_update (π : Fin k ↪ Fin n) (x : BitString n) (u : BitString k)
    (i : Fin k) (c : Bool) :
    restrictTo π x (update u i c) = update (restrictTo π x u) (π i) c := by
  funext j
  by_cases hj : ∃ r, π r = j
  · obtain ⟨r,rfl⟩ := hj
    by_cases hr : r = i
    · subst r;simp
    simp [hr]
  rw [restrict_out hj,update_of_ne (fun h => hj ⟨i,h.symm⟩),restrict_out hj]

lemma Projection.restrictTo (hp : Projection e) (π : Fin k ↪ Fin n) (x : BitString n) :
    Projection (e ∘ SatFlow.restrictTo π x) := by
  intro i
  rcases hp i with ⟨c,hc⟩|⟨j,hj⟩
  · exact .inl ⟨c,fun _ => hc _⟩
  by_cases h : ∃ r, π r = j
  · obtain ⟨r,rfl⟩ := h
    exact .inr ⟨r,fun u => (hj _).trans (restrict_in _ _ _ _)⟩
  exact .inl ⟨x j,fun u => (hj _).trans (restrict_out h x u)⟩

lemma Alternates.restrictTo {K : Type} {θ : BitString n → K}
    (h : Alternates θ) (π : Fin k ↪ Fin n) (x : BitString n) :
    Alternates (θ ∘ SatFlow.restrictTo π x) := by
  intro u i
  simp only [comp_apply,restrict_update]
  have hi := h (SatFlow.restrictTo π x u) (π i)
  rwa [restrict_in] at hi

end QGCT.Quantum.SatFlow
