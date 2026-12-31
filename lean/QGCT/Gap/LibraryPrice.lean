module

public import QGCT.Gap.LibraryGuard

/-!
# Extending a price whose gate checks are confined to a small library

Add one copy of the price guarding the library to k copies of a
locally valid price. Cap the result at the guard threshold. Any
pool containing an external input is already saturated.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

structure Local (U : Pool n) (b : ℕ) where
  value : Pool n → ℕ
  mono : Monotone value
  free : value (inputs n) = 0
  square (S T : Pool n) : value (S ∪ T) + value (S ∩ T) ≤ value S + value T
  step (S : Pool n) (hS : S ⊆ U) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) : value (insert (applyGate o v) S) ≤ value S + b

namespace Local

variable (p : Local U b) (h : Guard U s) (k : ℕ)

def raw (S : Pool n) := h.budget*(k*p.value S) + b*h.price.value S

theorem raw_mono : Monotone (p.raw h k) :=
  fun _ _ he => Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (p.mono he)))
    (Nat.mul_le_mul_left _ (h.price.mono he))

theorem raw_square (S T : Pool n) : p.raw h k (S ∪ T) + p.raw h k (S ∩ T) ≤
    p.raw h k S + p.raw h k T := by
  unfold raw
  linarith only [Nat.mul_le_mul_left (h.budget*k) (p.square S T),
    Nat.mul_le_mul_left b (h.price.submod S T)]

theorem raw_step (S : Pool n) (hs : S ⊆ U) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    p.raw h k (insert (applyGate o v) S) ≤ p.raw h k S + (k+1)*h.budget*b := by
  unfold raw
  linarith only [Nat.mul_le_mul_left (h.budget*k) (p.step S hs o v hv),
    Nat.mul_le_mul_left b (h.price.step S o v hv)]

theorem raw_large (he : ¬S ⊆ U) : h.budget*(s*b) ≤ p.raw h k S := by
  rw [show h.budget*(s*b) = b*(s*h.budget) by ring]
  exact (Nat.mul_le_mul_left b (h.large he)).trans (Nat.le_add_left _ _)

def extend : SubmodPrice n ((k+1)*h.budget*b) where
  value S := min (h.budget*(s*b)) (p.raw h k S)
  mono := fun _ _ he => min_le_min le_rfl (p.raw_mono h k he)
  free := by simp [raw,p.free,h.price.free]
  submod S T := by
    rw [Nat.add_comm (min _ (p.raw h k (S ∪ T)))]
    exact Balance.cap_square (p.raw_mono h k Set.inter_subset_left)
      (p.raw_mono h k Set.inter_subset_right) (by rw [add_comm]; exact p.raw_square h k S T)
  step S o v hv := by
    by_cases hs : S ⊆ U
    · have he := p.raw_step h k S hs o v hv
      omega
    rw [min_eq_left (p.raw_large h k hs)]
    exact (min_le_left _ _).trans (Nat.le_add_right _ _)

theorem extend_lower (S : Pool n) :
    h.budget*min (s*b) (k*p.value S) ≤ (p.extend h k).value S := by
  exact le_min (Nat.mul_le_mul_left _ (min_le_left _ _))
    ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.le_add_right _ _))

include h

theorem compare (hb : 0 < b) (S : Pool n) :
    min (s*b:ℕ) (k*p.value S) ≤ ((k+1:ℕ):ℝ) * maximumPrice S * b := by
  have hp := h.positive
  have he := price_le_maximum (p.extend h k) (by positivity) S
  rw [div_le_iff₀ (by positivity)] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp)
  rw [← Nat.cast_mul]
  apply (Nat.cast_le.mpr (p.extend_lower h k S)).trans
  apply he.trans_eq
  push_cast
  ring

theorem upper (hb : 0 < b) (S : Pool n) (hl : ((k+1:ℕ):ℝ) * maximumPrice S < s) :
    (k:ℝ) * ((p.value S:ℝ)/b) ≤ ((k+1:ℕ):ℝ) * maximumPrice S := by
  have he := p.compare h k hb S
  rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul] at he
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact (min_le_iff.mp he).resolve_left
    (not_le_of_gt (mul_lt_mul_of_pos_right hl (Nat.cast_pos.mpr hb)))

theorem lower {r : ℝ} (hb : 0 < b) (S : Pool n)
    (hr : ((k+1:ℕ):ℝ)*r ≤ s)
    (hp : ((k+1:ℕ):ℝ)*r*b ≤ k*(p.value S:ℝ)) :
    r ≤ maximumPrice S := by
  have he := p.compare h k hb S
  rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.succ_pos k))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hb)
  exact (le_min (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)) hp).trans he

end Local

end QGCT.Gap.Library
