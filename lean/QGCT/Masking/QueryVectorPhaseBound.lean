module

public import QGCT.Masking.QueryVectorLineMass

/-!
# Full multiplicity lower bound against all affordable permutations of the tensor rows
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

variable {t : ℕ} {T : Fin (m+1) → Payload j}

variable [Fintype I] {a b : Fin (m+1)}

/-- Simultaneous for every nonempty pair of sets of active tensor slots.
Only the forward cost of the permutation appears in this bound. -/
theorem Family.phase_bound (hT : Family E t k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm R) (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    {S L : Finset I} (hs : S.Nonempty) (hl : L.Nonempty) :
    (2^n)^(Fintype.card I-1)*(r+1) ≤
      #{z | phase (π ∘ E.write (T a)) S z ≠ phase (σ ∘ E.write (T b)) L (ρ z)} := by
  rcases he.lt_or_gt with h|h
  · obtain ⟨i,hi⟩ := hl
    apply le_trans (b:=#{z | phase (σ ∘ E.write (T b)) L z ≠
      phase (π ∘ E.write (T a)) S (ρ.symm z)})
    · apply mass i
      intro z
      let v := line i z
      let u := ρ.symm ∘ v
      have hu (x) : ρ (u x) = v x := ρ.apply_symm_apply _
      have hv := (vary_packed A B ρ q hc u v hu).2.trans (Nat.add_le_add_right
        (line_varies B i z) _)
      obtain ⟨Y,hY⟩ := matched A B ρ q hc u v hu hv
      exact (hT.separated h).on_line hσ hπ.2 L S hi hY.symm ((vary_sites A u).trans hv)
    apply card_le_card_of_injOn ρ.symm _ ρ.symm.injective.injOn
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ρ.apply_symm_apply]
    exact Ne.symm (mem_filter.mp hz).2
  obtain ⟨i,hi⟩ := hs
  apply mass i
  intro z
  let u := line i z
  let v := ρ ∘ u
  have hu (x) : ρ (u x) = v x := rfl
  have hv := (vary_packed A B ρ q hc u v hu).1.trans (Nat.add_le_add_right
    (line_varies A i z) _)
  obtain ⟨Y,hY⟩ := matched A B ρ q hc u v hu ((line_varies A i z).trans
    (Nat.le_add_right _ k))
  exact (hT.separated h).on_line hπ hσ.2 S L hi hY ((vary_sites B v).trans hv)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
