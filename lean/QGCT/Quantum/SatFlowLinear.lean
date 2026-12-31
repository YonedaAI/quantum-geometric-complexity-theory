module

public import QGCT.Quantum.SatFlowVariations

/-!
# A quantitative all-length witness under any linear size ceiling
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

variable {d : BitString (Span b) → BitString L} {f : Dictionary b}
    {u v' : BitString (Count b)}

def unit (a : ℕ) := 4*(2*a+1)*13000
def rate (a : ℕ) := 4*unit a
def cutoff (a : ℕ) := 6740 + 13000*Count (rate a)

lemma large_scale {a : ℕ} (hl : cutoff a ≤ L) :
    ∃ b, rate a < b ∧ 3000*Count b + 740 ≤ L ∧ L ≤ 13000*Count b := by
  unfold cutoff at hl
  obtain ⟨b,_,h₀,h₁⟩ := scale (show 6740 ≤ L by omega)
  refine ⟨b,?_,h₀,h₁⟩
  by_contra! h
  have hc : Count b ≤ Count (rate a) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) h
  omega

lemma required {a : ℕ} (hb : rate a < b) (h : Count b ≤ unit a * (2*Rows b+k)) :
    Count b < rate a*k := by
  have ht : rate a * Rows b < Count b := by
    rw [Count,Nat.mul_comm (Rows b) b]
    exact Nat.mul_lt_mul_of_pos_right hb (by unfold Rows;positivity)
  unfold rate at hb ht ⊢
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  rw [Nat.mul_assoc] at ht ⊢
  omega

lemma forced_order {a : ℕ} (hb : rate a < b) (hl : L ≤ 13000 * Count b)
    (hp : Projection d) (hs : Specializes b d) (hc : ComputesSAT C)
    (hf : f ∈ hard b) (hg : C.size ≤ a*L) :
    ((Count b / rate a : ℕ):ℝ) < orderInfo C d f := by
  by_contra! h
  have hn : 0 < Count b :=
    Nat.mul_pos (by unfold Rows;positivity) (by omega)
  have hu : 2*C.size + 1 ≤ (2*a+1)*13000*Count b := by
    have hi := hg.trans (Nat.mul_le_mul_left a hl)
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    omega
  have hk := (order_capacity hp hs hc hf h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hu))
  rw [sq,← Nat.mul_assoc 4, Nat.mul_comm (4*((2*a+1)*13000)) (Count b), Nat.mul_assoc (Count b)] at hk
  have he := Nat.le_of_mul_le_mul_left hk hn
  rw [← Nat.mul_assoc 4] at he
  exact (required hb he).not_ge (Nat.mul_div_le _ _)

end QGCT.Quantum.SatFlow
