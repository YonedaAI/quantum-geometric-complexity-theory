module

public import QGCT.Masking.QueryVectorBlocks

/-!
# A field-independent certificate for rank separation of all completions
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

def equation (u v : Fin j → K) (w : Fin m → K) : (Labels j m → K) →ₗ[K] K where
  toFun x := x ⬝ᵥ Sum.elim u (Sum.elim (-v) (-w))
  map_add' := fun x y => add_dotProduct x y _
  map_smul' := fun b x => smul_dotProduct b x _

theorem equation_row (u v : Fin j → K) (w : Fin m → K)
    (x y : BitString j) (z : BitString m) :
    equation u v w (Cube.row K (concatenate x y z)) =
      Cube.row K x ⬝ᵥ u - (Cube.row K y ⬝ᵥ v + Cube.row K z ⬝ᵥ w) := by
  change (Cube.row K (concatenate x y z)) ⬝ᵥ (Sum.elim u (Sum.elim (-v) (-w))) = _
  simp only [dotProduct, Fintype.sum_sum_type, Cube.row, concatenate, Sum.elim_inl,
    Sum.elim_inr,Pi.neg_apply,mul_neg,sum_neg_distrib]
  abel

def Clear (φ : BitString j → BitString n) (k r : ℕ) (U V : Payload j) :=
  ∀ B : Frames n j k, r < exceptions (rowTest φ V B) U

theorem Clear.test (h : Clear φ k r U V) (hφ : Function.Injective φ)
    (hF : F ∘ φ = U) (hG : G ∘ φ = V) (H L : Palette j k) (Y : Dictionary n k)
    (u : Fin j → K) (hu : u ≠ 0) (v : Fin j → K) (w : Fin (n+k) → K) :
    r < #{x | (table K (H.val ∘ F)).mulVec u x ≠
      (table K (L.val ∘ G)).mulVec v x + (table K Y.val).mulVec w x} := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hp : equation u v w (Pi.single (Sum.inl i) 1) ≠ 0 := by
    change Pi.single (Sum.inl i) (1:K) ⬝ᵥ Sum.elim u (Sum.elim (-v) (-w)) ≠ 0
    rw [single_dotProduct,one_mul]
    exact hi
  obtain ⟨C,hC,hc⟩ := Cube.cover (equation u v w) (Sum.inl i) hp
  apply (h (H,L,Y,⟨C,i,hC⟩)).trans_le
  apply card_le_card_of_injOn φ _ hφ.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hx).2 ?_⟩
  apply hc
  rw [equation_row,sub_eq_zero,← hF,← hG]
  exact e

theorem Clear.distance (K : Type*) [Field K] (h : Clear φ k r U V) (hφ : Function.Injective φ)
    (hF : F ∘ φ = U) (hG : G ∘ φ = V) (H L : Palette j k) (hn : 0<n)
    (q : Mode) (Y : BitString n → BitString m) (hc : q.cost (coordinates Y) ≤ k) :
    DistanceMod r (table K (H.val ∘ F)) ((table K (L.val ∘ G)).fromCols (table K Y)) := by
  obtain ⟨Z,hZ⟩ := dictionary hn q Y hc
  intro u hu a
  obtain ⟨w,hw⟩ := table_span K hZ
    (show (table K Y).mulVec (a ∘ Sum.inr) ∈ LinearMap.range (table K Y).mulVecLin from ⟨_,rfl⟩)
  rw [Matrix.fromCols_mulVec,← hw,Matrix.mulVecLin_apply]
  exact h.test hφ hF hG H L Z u hu (a ∘ Sum.inl) w

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
