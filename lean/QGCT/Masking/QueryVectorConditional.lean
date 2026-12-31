module

public import QGCT.Masking.QueryVectorAllFields

/-!
# Any cheap two-output predicate balanced conditionally in the new symbol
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

variable {K : Type*} [Field K] {r : ℕ} {φ : BitString j → BitString n}
    {F G : BitString n → BitString j} {U V : Payload j} {J : Encoder n j}

set_option synthInstance.maxSize 512

/-- Conditional balance is imposed only in the first argument.
The first block will come from the later member of an ordered family. -/
def Conditional (k : ℕ) (π : BooleanFunction (j+j)) :=
  Cheap (k+4*j) π ∧ ∀ y, SpreadOut (fun x : BitString j => π (Fin.append x y)) (2^(j-1))

abbrev Challenges (n j k : ℕ) :=
  {π : BooleanFunction (j+j) // Conditional k π} ×
  (BitString n × Bool) × {g : BooleanFunction n // Cheap k g}

def challengeCost (n j k : ℕ) :=
  classExponent (j+j) (k+4*j) + (n+1+classExponent n k)

theorem challenge_count (n j k : ℕ) :
    Fintype.card (Challenges n j k) ≤ 2^challengeCost n j k := by
  have hc : Fintype.card {π : BooleanFunction (j+j) // Conditional k π} ≤
      2^classExponent (j+j) (k+4*j) := by
    apply le_trans _ (class_card ..)
    exact Fintype.card_le_of_injective (fun x => ⟨x.val,x.property.1⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun y : {g : BooleanFunction (j+j) // Cheap (k+4*j) g} => y.val) h))
  simp only [Challenges,Fintype.card_prod,rows,Fintype.card_bool,challengeCost,pow_add,pow_one]
  exact Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (class_card ..))

def challenge (φ : BitString j → BitString n) (V : Payload j)
    (B : Challenges n j k) (x z : BitString j) :=
  B.1.val (Fin.append z (V x)) = Variant B.2.2.val B.2.1.1 B.2.1.2 (φ x)

theorem challenge_half (φ : BitString j → BitString n) (V : Payload j)
    (B : Challenges n j k) : Half (challenge φ V B) := by
  intro x
  apply le_trans _ (B.1.property.2 (V x) (Variant B.2.2.val B.2.1.1 B.2.1.2 (φ x)))
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩

def Strong (φ : BitString j → BitString n) (k r : ℕ) (U V : Payload j) :=
  ∀ B : Challenges n j k, r < exceptions (challenge φ V B) U

theorem Strong.protected (h : Strong φ k r U V) (hφ : Function.Injective φ)
    {π : BooleanFunction (j+j)} (hπ : Conditional k π) {g : BooleanFunction n}
    (hg : ∀ x, g (φ x) = π (Fin.append (U x) (V x))) :
    HardBall g k k r := by
  intro a b t he
  rw [variant_edits] at he
  have hx : (k:ℝ) < maximumPrice {t} := by
    by_contra! ht
    apply (h (⟨π,hπ⟩,(a,b),⟨t,ht⟩)).not_ge
    apply le_trans _ he
    apply card_le_card_of_injOn φ _ hφ.injOn
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hg]
    exact (mem_filter.mp hx).2
  exact ⟨Nat.cast_lt (α:=ℝ) |>.mp (hx.trans_le (maximum_complexity _)),hx⟩

def combineBus (j : ℕ) (z : BitString (j+j)) := shift (front j j z) (back j j z)

theorem combine_cost (j : ℕ) : poolCost (coordinates (combineBus j)) ≤ 4*j := by
  have hh (i : Fin j) : size (fun x => combineBus j x i) ≤ 4 :=
    ((Synthesis.of_mem (s:=inputs (j+j)) ⟨Fin.natAdd j i,rfl⟩).xor
      (Synthesis.of_mem (s:=inputs (j+j)) ⟨Fin.castAdd j i,rfl⟩)).complexity_le
  apply (range_cost _).trans
  simpa [size,mul_comm] using sum_le_sum (s:=univ) (fun i _ => hh i)

theorem combine_conditional {π : BooleanFunction j} (hπ : π ∈ decoders j (2^(j-1)) k) :
    Conditional k (π ∘ combineBus j) := by
  constructor
  · rw [Cheap,Nat.cast_add,add_comm (k:ℝ)]
    exact (maximum_singleton _ _).trans (add_le_add
      ((maximum_cost _).trans (Nat.cast_le.mpr (combine_cost _))) hπ.2)
  intro y b
  apply le_trans _ (hπ.1 b)
  apply card_le_card_of_injOn (Rigidity.translate y) _ (Rigidity.translate y).injective.injOn
  intro z hz
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simpa only [Function.comp_apply,combineBus,front_append,back_append,Rigidity.translate_apply,
    shift_comm y z] using (mem_filter.mp hz).2

theorem Strong.xor (h : Strong φ k r U V) (hφ : Function.Injective φ) :
    Protected φ (decoders j (2^(j-1)) k) k r (add U V) := by
  intro π hπ g hg
  apply h.protected hφ (combine_conditional hπ)
  intro x
  simpa [combineBus,add] using congrFun hg x

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
