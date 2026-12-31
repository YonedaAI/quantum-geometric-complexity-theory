module

public import QGCT.Masking.QueryVectorRowTests

/-!
# Counting simultaneous low-price recodings of whole output alphabets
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

variable {F : BitString n → BitString j}

abbrev Palette (j k : ℕ) :=
  {H : BitString j → BitString j //
    Function.Injective H ∧ Mode.prices.cost (coordinates H) ≤ k}

def colorCost (j k : ℕ) := classExponent (j+j) (k+(2*j+1))

theorem color_count (j k : ℕ) : Fintype.card (Palette j k) ≤ 2^colorCost j k := by
  apply le_trans _ (class_card ..)
  exact Fintype.card_le_of_injective
    (fun H => ⟨multiplex H.val,multiplex_cheap Mode.prices _ H.property.2⟩)
    (fun _ _ he => Subtype.ext (multiplex_injective (congrArg Subtype.val he)))

def plain (j k : ℕ) : Palette j k := by
  refine ⟨id,Function.injective_id,?_⟩
  apply Nat.ceil_le.mpr
  apply le_trans (maximum_cost _)
  rw [show coordinates (id : BitString j → BitString j) = inputs j from rfl,
    show poolCost (inputs (U:=Bool) j) = 0 from (optimalPrice j).free]
  exact Nat.cast_le.mpr (Nat.zero_le _)

/-- A certificate can put unrelated coefficients on a new output block,
an old output block, and an auxiliary block. Only the first is required
to have a nonzero coefficient. -/
abbrev Labels (j m : ℕ) := Fin j ⊕ Fin j ⊕ Fin m

def concatenate (x y : BitString j) (z : BitString m) : Labels j m → Bool :=
  Sum.elim x (Sum.elim y z)

abbrev Certificate (j m : ℕ) :=
  {C : Cube.Code (Labels j m) // ∃ i, Cube.exclusive (Cube.accepts C) (Sum.inl i)}

theorem certificate_count (j m : ℕ) :
    Fintype.card (Certificate j m) ≤ 2^Cube.cost (j+(j+m)) := by
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  simpa [Labels] using Cube.card_code (I:=Labels j m)

theorem certificate_half (C : Certificate j m) (y : BitString j) (z : BitString m) :
    #{x | Cube.accepts C.val (concatenate x y z)} ≤ 2^(j-1) := by
  obtain ⟨i,hi⟩ := C.property
  let P := fun x => Cube.accepts C.val (concatenate x y z)
  have hh : #{x | P x} ≤ #{x | ¬P x} := by
    apply card_le_card_of_injOn (Rigidity.translate (oneBit i)) _
      (Rigidity.translate _).injective.injOn
    intro x hx
    rw [mem_coe,mem_filter,Rigidity.translate_apply]
    refine ⟨mem_univ _,fun he => ?_⟩
    have hf := hi _ _ (mem_filter.mp hx).2 he (by
      intro a ha
      cases a with
      | inl a =>
        have hb : a≠i := fun he => ha (congrArg Sum.inl he)
        simp [concatenate,shift,oneBit,hb]
      | inr a => rfl)
    have hl := congrFun hf (Sum.inl i)
    simp [concatenate,shift,oneBit] at hl
  have hu := card_filter_add_card_filter_not (s:=univ) (fun x => P x)
  rw [card_univ,rows,show (2:ℕ)^j=2^(j-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel (Fin.pos i)]] at hu
  exact (show #{x | P x} ≤ 2^(j-1) by omega)

abbrev Frames (n j k : ℕ) :=
  Palette j k × Palette j k × Dictionary n k × Certificate j (n+k)

set_option synthInstance.maxSize 512

def frameCost (n j k : ℕ) := colorCost j k + (colorCost j k +
  (charges n k + Cube.cost (j+(j+(n+k)))))

theorem frame_count (n j k : ℕ) : Fintype.card (Frames n j k) ≤ 2^frameCost n j k := by
  simp only [Frames,frameCost,Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul (color_count ..) (Nat.mul_le_mul (color_count ..)
    (Nat.mul_le_mul (dictionary_count ..) (certificate_count ..)))

def rowTest (φ : BitString j → BitString n) (V : Payload j)
    (B : Frames n j k) (x z : BitString j) := Cube.accepts B.2.2.2.val
      (concatenate (B.1.val z) (B.2.1.val (V x)) (B.2.2.1.val (φ x)))

theorem rowTest_half (φ : BitString j → BitString n) (V : Payload j)
    (B : Frames n j k) : Half (rowTest φ V B) := by
  intro x
  apply le_trans _ (certificate_half B.2.2.2 (B.2.1.val (V x)) (B.2.2.1.val (φ x)))
  apply card_le_card_of_injOn B.1.val _ B.1.property.1.injOn
  exact fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
