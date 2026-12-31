module

public import QGCT.Masking.QueryVectorAgreementDecay

/-!
# A normalized rank margin from exponential decay of slot agreement
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

def remainder (n r : ℕ) := ((2^n-r : ℕ) : ℝ)/(2:ℝ)^n

theorem remainder_nonneg (n r : ℕ) : 0≤remainder n r := by unfold remainder;positivity

theorem remainder_le (n r : ℕ) : remainder n r ≤ 1 := by
  unfold remainder
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Nat.sub_le (2^n) r

theorem remainder_lt (n r : ℕ) : remainder n (r+1) < 1 := by
  unfold remainder
  rw [div_lt_one (by positivity)]
  exact_mod_cast Nat.sub_lt (show 0<(2:ℕ)^n by positivity) (show 0<r+1 by omega)

variable [Fintype I] [DecidableEq I] {J : Type*} [DecidableEq J]
    {K : Type*} [Field K] {r : ℕ}

theorem mass_frequency (i : I) (P : R → Prop) [DecidablePred P]
    (hh : (2^n)^(Fintype.card I-1)*r ≤ #{z | ¬ P z}) :
    frequency P ≤ remainder n r := by
  let M := (2^n)^(Fintype.card I-1)
  have hp := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  have hc : Fintype.card R = M*2^n := by
    rw [Fintype.card_fun,rows]
    unfold M
    rw [← pow_succ,Nat.sub_add_cancel hp]
  have ht := card_filter_add_card_filter_not (s:=univ) P
  rw [card_univ,hc] at ht
  have he : #{z | P z} ≤ M*(2^n-r) := by
    rw [Nat.mul_sub]
    change M*r ≤ _ at hh
    rw [← ht, Nat.add_sub_assoc hh]
    exact Nat.le_add_right ..
  rw [frequency,hc]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)).trans
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by unfold M; positivity),Nat.cast_pow,
    Nat.cast_ofNat]
  exact le_rfl

def shortfall (D d : ℕ) := ((D-2*d : ℕ) : ℝ)/D

theorem LabelSupport.shortfall_le [Fintype J] {F G : R → J} {U : Matrix R R K}
    (hu : LabelSupport F G U) (ρ : Equiv.Perm R) :
    shortfall (Fintype.card R) (U - QGCT.GeometricComplexity.basisMap K ρ).rank ≤
      frequency (fun z => F z = G (ρ z)) := by
  have hr := hu.distance ρ
  have ht := card_filter_add_card_filter_not (s:=univ) (fun z => F z = G (ρ z))
  rw [card_univ] at ht
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Nat.sub_le_iff_le_add.mpr
  rw [← ht]
  apply Nat.add_le_add
  · exact le_rfl
  apply le_trans _ hr
  apply card_le_card
  intro x hx
  simpa using hx

theorem rank_decay [Fintype J] (F G : BitString n → J)
    (ρ : Equiv.Perm R) (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (hf : ∀ i, (2^n)^(Fintype.card I-1)*r ≤ #{z | F (z i) ≠ G (ρ z i)})
    (U : Matrix R R K) (hu : LabelSupport (fun z => F ∘ z) (fun z => G ∘ z) U) :
    shortfall (Fintype.card R) (U - QGCT.GeometricComplexity.basisMap K ρ).rank ^ 2 ≤
      remainder n r ^ (Fintype.card I-k) := by
  have hh := agreement_decay F G ρ A B q hc _ (remainder_nonneg n r) (remainder_le n r)
    (fun i => mass_frequency i _ (hf i))
  exact (pow_le_pow_left₀ (by unfold shortfall;positivity) (hu.shortfall_le ρ) 2).trans hh

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
