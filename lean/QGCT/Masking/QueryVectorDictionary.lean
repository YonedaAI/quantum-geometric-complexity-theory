module

public import QGCT.Masking.QueryVectorAddress

/-!
# A finite dictionary containing every cheap linear auxiliary space over every field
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

abbrev Dictionary (n k : ℕ) :=
  {Y : BitString n → BitString (n+k) // Mode.prices.cost (coordinates Y) ≤ k}

def charges (n k : ℕ) := classExponent (n+(n+k)) (k+(2*(n+k)+1))

theorem dictionary_count (n k : ℕ) : Fintype.card (Dictionary n k) ≤ 2^charges n k := by
  apply le_trans _ (class_card ..)
  exact Fintype.card_le_of_injective
    (fun Y => ⟨multiplex Y.val,multiplex_cheap Mode.prices _ Y.property⟩)
    (fun _ _ he => Subtype.ext (multiplex_injective (congrArg Subtype.val he)))

theorem dictionary (hn : 0<n) (q : Mode) (F : BitString n → BitString j)
    (h : q.cost (coordinates F) ≤ k) :
    ∃ Y : Dictionary n k, coordinates F ⊆ coordinates Y.val := by
  let S := coordinates F
  have hc : Fintype.card S ≤ Fintype.card (Fin (n+k)) := by
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq,Fintype.card_fin]
    exact (q.count S).trans (Nat.add_le_add_left h _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Fin (n+k) → BooleanFunction n :=
    Function.extend e (fun t : S => t.val) (fun _ x => x ⟨0,hn⟩)
  have he (t : S) : f (e t) = t.val := e.injective.extend_apply _ _ _
  let Y := fun x i => f i x
  have hs : S ⊆ coordinates Y := fun g hg => ⟨e ⟨g,hg⟩,he ⟨g,hg⟩⟩
  have ht : coordinates Y ⊆ inputs n ∪ S := by
    rintro _ ⟨i,rfl⟩
    change f i ∈ _
    by_cases hi : ∃ t, e t = i
    · obtain ⟨t,rfl⟩ := hi
      rw [he]
      exact Or.inr t.property
    rw [show f i = _ from Function.extend_apply' (fun t : S => t.val)
      (fun _ x => x ⟨0,hn⟩) i hi]
    exact Or.inl ⟨⟨0,hn⟩,rfl⟩
  have hp := (maximum_inputs ht).trans ((q.price_le _).trans (Nat.cast_le.mpr h))
  exact ⟨⟨Y,Nat.ceil_le.mpr hp⟩,hs⟩

def table (K : Type*) [Field K] (F : BitString n → BitString j) :
    Matrix (BitString n) (Fin j) K := Matrix.of fun x => Cube.row K (F x)

theorem table_span (K : Type*) [Field K] {F : BitString n → BitString j}
    {Y : BitString n → BitString m} (h : coordinates F ⊆ coordinates Y) :
    LinearMap.range (table K F).mulVecLin ≤ LinearMap.range (table K Y).mulVecLin := by
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  obtain ⟨b,hb⟩ := h (show (fun x => F x i) ∈ coordinates F from ⟨i,rfl⟩)
  refine ⟨b,?_⟩
  funext x
  change (if Y x b then (1:K) else 0) = if F x i then 1 else 0
  rw [show Y x b = F x i from congrFun hb x]

theorem DistanceMod.shrink {K I J L M : Type*} [Field K] [Fintype I] [Fintype J]
    [Fintype L] [Fintype M] {A : Matrix I J K} {B : Matrix I L K} {C : Matrix I M K}
    {r : ℕ} (h : DistanceMod r A B)
    (hs : LinearMap.range C.mulVecLin ≤ LinearMap.range B.mulVecLin) : DistanceMod r A C := by
  intro u hu v
  obtain ⟨w,hw⟩ := hs (show C.mulVec v ∈ LinearMap.range C.mulVecLin from ⟨v,rfl⟩)
  rw [← show B.mulVec w = C.mulVec v from hw]
  exact h _ hu _

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
