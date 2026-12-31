module

public import QGCT.Masking.QueryVectorTwoDirections

/-!
# Avoiding every affordable transfer between two earlier and later outputs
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

variable {r : ℕ} {E : Encoder n j} {U V : Payload j}
    {π σ : BooleanFunction j} {T : Fin (m+1) → Payload j}
set_option synthInstance.maxSize 1024

def RowCode.read (C : RowCode n k) (b : Bool) :=
  if b then RowCode.push C else RowCode.pull C

abbrev References (n j k : ℕ) :=
  RowCode n k × Bool × {π : BooleanFunction j // π ∈ decoders j (2^(j-1)) k} ×
    {σ : BooleanFunction j // Cheap k σ}

def referenceCost (n j k : ℕ) := (charges n k + (n+k)*n) + (1+
  (classExponent j k + classExponent j k))

theorem reference_count (n j k : ℕ) :
    Fintype.card (References n j k) ≤ 2^referenceCost n j k := by
  have hd : Fintype.card {π : BooleanFunction j // π ∈ decoders j (2^(j-1)) k} ≤
      2^classExponent j k := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using
      (show Nat.card (decoders j (2^(j-1)) k) ≤ 2^classExponent j k from by
        rw [Nat.card_coe_set_eq];exact decoder_count ..)
  have hr := rowCode_count n k
  unfold RowCode at hr
  rw [Fintype.card_prod] at hr
  unfold References
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,referenceCost,
    pow_add,pow_add _ 1,pow_one,pow_add _ (classExponent j k)]
  exact Nat.mul_le_mul hr (Nat.mul_le_mul_left _
    (Nat.mul_le_mul hd (class_card ..)))

def reference (E : Encoder n j) (V : Payload j) (B : References n j k)
    (x z : BitString j) :=
  B.2.2.1.val z = B.2.2.2.val (E.write V (RowCode.read B.1 B.2.1 (E.embed x)))

theorem reference_half (E : Encoder n j) (V : Payload j)
    (B : References n j k) : Half (reference E V B) := by
  intro x
  apply le_trans _ (B.2.2.1.property.1 (B.2.2.2.val
    (E.write V (RowCode.read B.1 B.2.1 (E.embed x)))))
  apply card_le_card
  exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

def DistinctFrom (E : Encoder n j) (k r : ℕ) (U V : Payload j) :=
  ∀ B : References n j k, r < exceptions (reference E V B) U

theorem DistinctFrom.errors (h : DistinctFrom E k r U V)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : Cheap k σ)
    (C : RowCode n k) (b : Bool) :
    r < Noise.edits (π ∘ E.write U) ((σ ∘ E.write V) ∘ RowCode.read C b) := by
  apply (h (C,b,⟨π,hπ⟩,⟨σ,hσ⟩)).trans_le
  apply card_le_card_of_injOn E.embed _ (Function.LeftInverse.injective E.section_id).injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Function.comp_apply,show E.write U (E.embed x) = U x from congrFun (E.recover U) x]
  exact (mem_filter.mp hx).2

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
