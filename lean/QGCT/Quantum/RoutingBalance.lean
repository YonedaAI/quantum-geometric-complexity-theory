module

public import QGCT.Quantum.RoutingCharge

/-!
# A lower bound for the sum of row and column deficits

Choose the least-deficient row and column in a square. If their deficits add up to k−t, the missing entries in the opposite direction give an extra t² in the sum.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}

variable {A : Fin m → Fin m → Prop}

open scoped Classical

variable {X Y : Finset (Fin m)} {r s k t : ℕ}

/-- A row with r holes forces all but at most r of the selected columns
to have at least s+t holes. -/
lemma heavy_columns (hr : missing (flip A) p = r) (hy : Y.card = k)
    (hs : ∀ q ∈ Y, s ≤ missing A q) (ht : ∀ q ∈ Y, A p q → s+t ≤ missing A q) :
    k*(s+t) ≤ (∑ q ∈ Y, missing A q) + r*t := by
  let B := Y.filter fun q => ¬ A p q
  have hB : B.card ≤ r := by
    rw [← hr]
    exact card_le_card fun q hq => mem_gaps.mpr (mem_filter.mp hq).2
  calc
    _ = ∑ _ ∈ Y, (s+t) := by simp [hy]
    _ ≤ ∑ q ∈ Y, (missing A q + if ¬ A p q then t else 0) := by
      refine sum_le_sum fun q hq => ?_
      by_cases e : A p q
      · simpa [e] using ht q hq e
      simpa [e] using hs q hq
    _ = (∑ q ∈ Y, missing A q) + B.card*t := by rw [sum_add_distrib,← sum_filter];simp [B]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _

/-- In a square of side k, if every present entry has total endpoint
deficit at least k, the sum of all 2k endpoint deficits is at least k².
The deficits measure missing entries in the entire matrix. -/
theorem balance (hk : X.card = k) (hy : Y.card = k)
    (h : ∀ p ∈ X, ∀ q ∈ Y, A p q → k ≤ missing (flip A) p + missing A q) :
    k*k ≤ (∑ p ∈ X, missing (flip A) p) + ∑ q ∈ Y, missing A q := by
  by_cases he : k = 0
  · simp [he]
  obtain ⟨p,hp,hr⟩ := exists_min_image X (missing (flip A)) (card_pos.mp (by omega))
  obtain ⟨q,hq,hs⟩ := exists_min_image Y (missing A) (card_pos.mp (by omega))
  let u := missing (flip A) p
  let v := missing A q
  by_cases hl : k ≤ u+v
  · calc
      k*k ≤ k*(u+v) := Nat.mul_le_mul_left _ hl
      _ = (∑ _ ∈ X, u) + ∑ _ ∈ Y, v := by simp [hk,hy,mul_add]
      _ ≤ _ := Nat.add_le_add (sum_le_sum hr) (sum_le_sum hs)
  let w := k-(u+v)
  have hw : k = u+v+w := by unfold w;omega
  have hc := heavy_columns (A := A) (p := p) (r := u) (t := w) rfl hy hs
    (fun y hye e => by
      have := h p hp y hye e
      change v+w ≤ _
      change k ≤ u+_ at this
      omega)
  have hd := heavy_columns (A := flip A) (p := q) (r := v) (t := w) rfl hk hr
    (fun x hxe e => by
      have := h x hxe q hq e
      change u+w ≤ missing (flip A) x
      change k ≤ _+v at this
      omega)
  change k*(v+w) ≤ _ at hc
  change k*(u+w) ≤ _ at hd
  rw [hw] at hc hd ⊢
  nlinarith only [hc,hd,Nat.zero_le (w*w)]

theorem loss_square (X : Finset (Fin m))
    (h : ∀ p q, A p q → X.card ≤ missing (flip A) p + missing A q) :
    X.card*X.card ≤ ∑ x ∈ X, loss A π x := by
  have e : (X.image π).card = X.card := card_image_of_injective X π.injective
  have hb := balance rfl e (fun p _ q _ => h p q)
  rw [sum_image π.injective.injOn] at hb
  simpa only [loss,sum_add_distrib] using hb

end QGCT.Quantum.Routing
