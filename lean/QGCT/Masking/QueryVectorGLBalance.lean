module

public import QGCT.Masking.QueryVectorGLGap

/-!
# Exact multiplicity of every output symbol of an adjustable encoder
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

variable {E : Encoder n j}

theorem output_class (hE : E.Adjusts k) (hk : 0<k)
    (U : Payload j) (y : BitString j) :
    #(labelClass (E.write U) y) = #(labelClass E.base (origin j)) := by
  obtain ⟨e,_,he⟩ := hE 1 hk (fun _ => origin n) U (fun _ => y) (fun _ _ _ => rfl)
  have hh (x) : E.base (e x) = origin j ↔ E.write U x = y := by
    have ht : E.base (e x) = shift y (E.write U x) := by
      funext i
      change E.base (e x) i = (E.write U x i ^^ y i)
      simpa only [shift_comm _ (origin n),shift_origin] using he x 0 i
    rw [ht]
    constructor
    · intro hx
      funext i
      have hi : (E.write U x i ^^ y i) = false := congrFun hx i
      revert hi
      cases E.write U x i <;> cases y i <;> decide
    intro hx
    simp [hx]
  apply le_antisymm
  · apply card_le_card_of_injOn e _ e.injective.injOn
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(hh x).mpr (mem_filter.mp hx).2⟩
  apply card_le_card_of_injOn e.symm _ e.symm.injective.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,(hh _).mp ?_⟩
  rw [e.apply_symm_apply]
  exact (mem_filter.mp hx).2

theorem output_uniform (hE : E.Adjusts k) (hk : 0<k) (U : Payload j) :
    UniformLabels (E.write U) (2^(n-j)) := by
  have hh : UniformLabels (E.write U) #(labelClass E.base (origin j)) :=
    output_class hE hk U
  have hc := hh.card
  rw [rows,rows] at hc
  intro y
  rw [hh]
  refine Nat.eq_of_mul_eq_mul_left (show 0<2^j by positivity) ?_
  rw [← hc,← pow_add,Nat.add_sub_of_le E.width_le]


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
