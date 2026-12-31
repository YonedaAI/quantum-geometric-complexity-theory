module

public import QGCT.Centered.Thresholds

/-!
# Arithmetic rank of one fixed system of public labels and binary marks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Matrix Cslib
open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

open QGCT.Transport QGCT.Refinement
variable {n j k d t : ℕ}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H
local notation "V" => (Q → BitString n)
local notation "Index" => CosetSection H × BooleanFunction j × Gal(Extension K p l / K)
variable {F G : BitString n → BitString j}
set_option synthInstance.maxSize 1024

local notation "Γ" => Gal(Extension K p l / K)

variable {α : Type*} {L : ℕ}
    (B : Stack α L t) (e : BitString n ≃ Row L t) (u : Tag α L t ≃ BitString j)

def raw (S : Set α) : ℕ :=
  QGCT.Refinement.loss h (u ∘ source B S ∘ e) (u ∘ target B S ∘ e)

theorem formula {cost : Set α → ℕ} (hc : Realizes B cost) (S : Set α) :
    2*t * raw h B e u S + (Fintype.card V + ((L - cost S)*(2*t))^Fintype.card Q) =
      2*t * Fintype.card V := by
  obtain ⟨c,he⟩ := hc S
  have hx := Clock.price h (c.rename e u)
  rw [Clock.short_rename,he] at hx
  exact hx

theorem offset {cost : Set α → ℕ} (hc : Realizes B cost) (hz : cost ∅ = 0) (S : Set α) :
    2*t * raw h B e u S + ((L - cost S)*(2*t))^Fintype.card Q =
      2*t * raw h B e u ∅ + (L*(2*t))^Fintype.card Q := by
  have hs := formula h B e u hc S
  have he := formula h B e u hc ∅
  rw [hz, Nat.sub_zero] at he
  omega

theorem index_one {cost : Set α → ℕ} (hc : Realizes B cost) (hz : cost ∅ = 0)
    (hb : ∀ S, cost S ≤ L) (hd : Fintype.card Q = 1) (S : Set α) :
    raw h B e u S = raw h B e u ∅ + cost S := by
  have h₁ := offset h B e u hc hz S
  rw [hd,pow_one,pow_one,Nat.sub_mul] at h₁
  have hh := Nat.mul_le_mul_right (2*t) (hb S)
  obtain ⟨c,_⟩ := hc S
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*t from Nat.mul_pos (by decide) c.pos)
  rw [mul_add, mul_comm (2*t) (cost S)]
  omega

theorem strictly_reflects {cost : Set α → ℕ} (hc : Realizes B cost)
    (hb : ∀ S, cost S ≤ L) (S T : Set α) :
    raw h B e u S ≤ raw h B e u T ↔ cost S ≤ cost T := by
  have hs := formula h B e u hc S
  have ht := formula h B e u hc T
  have hd : Fintype.card Q ≠ 0 := Fintype.card_ne_zero
  have hpos := (hc S).choose.pos
  constructor
  · intro hst
    by_contra! he
    have he₁ := hb S
    have lt : L - cost S < L - cost T := by omega
    have hl := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right lt
      (show 0<2*t by omega)) hd
    have hm := Nat.mul_le_mul_left (2*t) hst
    omega
  · intro hst
    by_contra! he
    have hl := Nat.mul_lt_mul_of_pos_left he (show 0<2*t by omega)
    have hm := Nat.pow_le_pow_left
      (Nat.mul_le_mul_right (2*t) (Nat.sub_le_sub_left hst L)) (Fintype.card Q)
    omega
end QGCT.Centered
