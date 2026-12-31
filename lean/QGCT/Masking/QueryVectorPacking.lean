module

public import QGCT.Masking.QueryVectorSeparation

/-!
# Hamming packing upper bounds for any protected linear family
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

variable {r : ℕ} {φ : BitString j → BitString n}
    {L : Set (BooleanFunction j)} {π : BooleanFunction j} {U : Payload j}
    {T : BitString d → Payload j} {J : Encoder n j}

theorem distance_triangle (f g h : BooleanFunction j) :
    Noise.edits f g ≤ Noise.edits h f + Noise.edits h g := by
  apply le_trans _ (card_union_le (differenceSet f h) (differenceSet g h))
  apply card_le_card
  intro x hx
  rcases eq_or_ne (h x) (f x) with he|he
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he ▸ (mem_filter.mp hx).2⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem packing (f : BitString d → BooleanFunction j)
    (h : ∀ x y, x≠y → 2*t < Noise.edits (f x) (f y)) :
    2^d * (2^j).choose t ≤ 2^(2^j) := by
  let S (x : BitString d) := sphere (f x) t
  have hd : (Set.univ : Set (BitString d)).PairwiseDisjoint S := by
    intro x _ y _ he
    apply disjoint_left.mpr
    intro g hx hy
    apply (h x y he).not_ge
    apply (distance_triangle _ _ g).trans
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,two_mul]
  have hu := card_le_univ (univ.biUnion S)
  rw [card_biUnion (by simpa using hd)] at hu
  simpa [S,sphere_card,BooleanFunction,BitString] using hu

theorem SpaceOf.packing (h : SpaceOf φ L k r T) (hφ : Function.Injective φ)
    (hπ : π∈L) (hp : Component π) (hk : 0<k) (ht : 2*t≤r) :
    2^d * (2^j).choose t ≤ 2^(2^j) :=
  Parallel.packing (fun x => π ∘ T x)
    (fun _ _ he => ht.trans_lt (h.separated hφ hπ hp hk he))

theorem SpaceOf.redundancy (h : SpaceOf φ L k r T) (hφ : Function.Injective φ)
    (hπ : π∈L) (hp : Component π) (hk : 0<k)
    (ht : 2*t≤r) (hu : 2^p*t ≤ 2^j) : d+p*t ≤ 2^j := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add,pow_mul]
  exact (Nat.mul_le_mul_left _ (blocks_choose (by positivity) hu)).trans
    (h.packing hφ hπ hp hk ht)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
