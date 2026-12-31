module

public import QGCT.Masking.QueryVectorGLAvoid

/-!
# Tensor labels raise both the scale and the optimum to the induction index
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

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

variable [DecidableEq J]

omit [DecidableEq I] in
theorem product_class {Q : Type*} [Fintype Q] [DecidableEq Q]
    (F : I → J) (b : Q → J) :
    #(labelClass (fun z : Q → I => F ∘ z) b) =
      ∏ i, #(labelClass F (b i)) := by
  rw [← Fintype.card_piFinset]
  apply congrArg Finset.card
  ext z
  simp [labelClass,funext_iff]

omit [DecidableEq I] in
theorem Largest.product {Q : Type*} [Fintype Q] [DecidableEq Q]
    {a : J} (ha : Largest F a) :
    Largest (fun z : Q → I => F ∘ z) (fun _ => a) := by
  intro b
  rw [product_class,product_class]
  exact prod_le_prod fun _ _ => ha _

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
    {A : GL (Q → I) K} {a : J}

theorem LabelSupport.product_iff [CharZero K]
    (hu : LabelSupport (fun z => F ∘ z) (fun z => G ∘ z) A.val) (ha : Largest F a) :
    (∃ V : GL (Q → I) K, Avoids (fun z => F ∘ z) (fun z => G ∘ z) V.val) ↔
      2*#(labelClass F a)^Fintype.card Q ≤ (Fintype.card I)^Fintype.card Q := by
  rw [hu.avoids_iff ha.product,product_class]
  simp

theorem LabelSupport.product_minimum [CharZero K]
    (hu : LabelSupport (fun z => F ∘ z) (fun z => G ∘ z) A.val)
    (ha : Largest F a) (hs : 2*#(labelClass F a)^Fintype.card Q ≤
      (Fintype.card I)^Fintype.card Q) :
    IsLeast {r | ∃ V : GL (Q → I) K, Avoids (fun z => F ∘ z) (fun z => G ∘ z) V.val ∧
      (A.val-V.val).rank = r} (#(labelClass F a)^Fintype.card Q) := by
  have hl : 2*#(labelClass (fun z : Q → I => F ∘ z) (fun _ => a)) ≤ Fintype.card (Q → I) := by
    rw [product_class]
    simpa using hs
  simpa [product_class] using hu.avoids_minimum ha.product hl


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
