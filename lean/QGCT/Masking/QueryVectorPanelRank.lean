module

public import QGCT.Masking.QueryVectorPanelMargins

/-!
# Amplified displacement from every inexpensive permutation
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

open Tilt

variable {M : Finset (BitString j)} {E : Encoder n j} {C : Sheets E w}
    {u t : ℕ} {π σ : BooleanFunction j} {U V : Payload j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

set_option synthInstance.maxSize 4096

open QGCT.GeometricComplexity

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem Spread.on_line (hT : Spread C M d k t u T) (he : b<a)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : Cheap k σ)
    {i : I} {z : R} {v : BitString n → R}
    {Y : Dictionary (n+k+2) k} (hm : Matched (line i z) v Y)
    (hd : #(varyingSites v) ≤ n+k) :
    2^w * (radius t u + 1) ≤ #{x ∈ E.live |
      labels (scalar (π ∘ E.write (T a))) (line i z x) ≠
      labels (scalar (σ ∘ E.write (T b))) (v x)} := by
  obtain ⟨D,hD⟩ := hm.phase_read hd {i} {i} (mem_singleton_self _)
    (π ∘ E.write (T a)) (σ ∘ E.write (T b))
  apply (hT.reading he hπ hσ D).trans
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨(mem_filter.mp hx).1,fun h => (mem_filter.mp hx).2 ((hD x).mp ?_)⟩
  have hh := congrFun (congrFun h i) 0
  simpa only [phase,QGCT.Langlands.Arithmetic.walsh,labels,scalar,prod_singleton,Function.comp_apply]
    using congrArg phaseSign hh

theorem Spread.conflicts (hT : Spread C M d k t u T) (he : a≠b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm R) (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k) :
    (2^w*(radius t u+1)) * ((2^n)^Fintype.card I - (2^n - #E.live)^Fintype.card I) ≤
    #E.live * #{z | labels (scalar (π ∘ E.write (T a))) z ≠
      labels (scalar (σ ∘ E.write (T b))) (ρ z)} := by
  rcases he.lt_or_gt with h|h
  · apply le_trans (b:=#E.live * #{z | labels (scalar (σ ∘ E.write (T b))) z ≠
      labels (scalar (π ∘ E.write (T a))) (ρ.symm z)})
    · apply first_amplification
      intro i z
      let v := line i z
      let u := ρ.symm ∘ v
      have hu (x) : ρ (u x) = v x := ρ.apply_symm_apply _
      have hv := (vary_packed A B ρ q hc u v hu).2.trans (Nat.add_le_add_right
        (line_varies B i z) _)
      obtain ⟨Y,hY⟩ := matched A B ρ q hc u v hu hv
      exact hT.on_line h hσ hπ.2 hY.symm ((vary_sites A u).trans hv)
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn ρ.symm _ ρ.symm.injective.injOn
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ρ.apply_symm_apply]
    exact Ne.symm (mem_filter.mp hz).2
  apply first_amplification
  intro i z
  let u := line i z
  let v := ρ ∘ u
  have hu (x) : ρ (u x) = v x := rfl
  have hv := (vary_packed A B ρ q hc u v hu).1.trans (Nat.add_le_add_right
    (line_varies A i z) _)
  obtain ⟨Y,hY⟩ := matched A B ρ q hc u v hu ((line_varies A i z).trans
    (Nat.le_add_right _ k))
  exact hT.on_line h hπ hσ.2 hY ((vary_sites B v).trans hv)

theorem Spread.distance {K : Type*} [Field K] (hT : Spread C M d k t u T) (he : a≠b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm R) (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    {V : Matrix R R K}
    (hu : LabelSupport (labels (scalar (π ∘ E.write (T a))))
      (labels (scalar (σ ∘ E.write (T b)))) V) :
    (2^w*(radius t u+1)) * ((2^n)^Fintype.card I - (2^n - 2^(w+j))^Fintype.card I) ≤
      2^(w+j) * (2*(V - basisMap K ρ).rank) := by
  rw [← C.total]
  apply (hT.conflicts he hπ hσ ρ A B q hc).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (hu.distance ρ)
  apply le_of_eq
  congr 2


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
