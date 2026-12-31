module

public import QGCT.Masking.QueryVectorPhaseRead

/-!
# Counting all signed tests on all tensor lines, independently of tensor degree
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

variable {r : ℕ} {E : Encoder n j} {U V : Payload j} {π σ : BooleanFunction j}
set_option synthInstance.maxSize 2048

def recordCost (n w k d : ℕ) :=
  charges w k + (((w+k)*n + (w+k)*2) + ((w+k)*n*d + (d+1)))

theorem record_count (n w k d : ℕ) : Fintype.card (Record n w k d) ≤ 2^recordCost n w k d := by
  have he : w+k ≤ 2^(w+k) := (Nat.lt_two_pow_self).le
  simp only [Record,Constraints,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_finset,Fintype.card_bool,recordCost,pow_add,pow_mul,pow_one]
  apply Nat.mul_le_mul (dictionary_count ..)
  rw [pow_add] at he
  have hp := Nat.pow_le_pow_left he n
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hp)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp d))

abbrev LineTests (n j k : ℕ) :=
  Record n (n+k+2) k (n+k) ×
  {π : BooleanFunction j // π ∈ decoders j (2^(j-1)) k} ×
  {σ : BooleanFunction j // Cheap k σ}

def lineCost (n j k : ℕ) :=
  recordCost n (n+k+2) k (n+k) + (classExponent j k + classExponent j k)

theorem line_count (n j k : ℕ) : Fintype.card (LineTests n j k) ≤ 2^lineCost n j k := by
  have hd : Fintype.card {π : BooleanFunction j // π ∈ decoders j (2^(j-1)) k} ≤
      2^classExponent j k := by
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]
    exact decoder_count ..
  rw [lineCost,pow_add,pow_add _ (classExponent j k)]
  unfold LineTests
  rw [Fintype.card_prod,Fintype.card_prod (α:={π : BooleanFunction j //
    π ∈ decoders j (2^(j-1)) k})]
  exact Nat.mul_le_mul (record_count ..) (Nat.mul_le_mul hd (class_card ..))

def lineTest (E : Encoder n j) (V : Payload j) (B : LineTests n j k) (x z : BitString j) :=
  phaseSign (B.2.1.val z) = read B.1 (B.2.2.val ∘ E.write V) (E.embed x)

theorem line_half (E : Encoder n j) (V : Payload j) (B : LineTests n j k) :
    Half (lineTest E V B) := by
  intro x
  by_cases he : ∃ z, lineTest E V B x z
  · obtain ⟨z,hz⟩ := he
    apply le_trans _ (B.2.1.property.1 (B.2.1.val z))
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,phaseSign_eq_iff.mp
      (((mem_filter.mp hy).2 : lineTest E V B x y).trans hz.symm)⟩
  simp [show ∀ z, ¬lineTest E V B x z from not_exists.mp he]

def Separated (E : Encoder n j) (k r : ℕ) (U V : Payload j) :=
  ∀ B : LineTests n j k, r < exceptions (lineTest E V B) U

theorem Separated.distinct (h : Separated E k r U V)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : Cheap k σ)
    (C : Record n (n+k+2) k (n+k)) :
    r < #{x | phaseSign ((π ∘ E.write U) x) ≠ read C (σ ∘ E.write V) x} := by
  apply (h (C,⟨π,hπ⟩,⟨σ,hσ⟩)).trans_le
  apply card_le_card_of_injOn E.embed _ (Function.LeftInverse.injective E.section_id).injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Function.comp_apply,show E.write U (E.embed x) = U x from congrFun (E.recover U) x]
  exact (mem_filter.mp hx).2

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
