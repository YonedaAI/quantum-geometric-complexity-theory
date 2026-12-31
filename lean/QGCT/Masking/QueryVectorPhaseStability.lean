module

public import QGCT.Masking.QueryVectorNoisyMass

/-!
# Two-sided stability of the full tensor obstruction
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

def editCharge (n k : ℕ) (a b : Fin (m+1)) (s t x y : ℕ) :=
  if b<a then x + min t (n+k)*y else y + min s (n+k)*x

theorem Family.phase_stable (hT : Family E t k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm R) (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    {S L : Finset I} (hs : S.Nonempty) (hl : L.Nonempty)
    (f g : BooleanFunction n) :
    let M := (2^n)^(Fintype.card I-1)
    M*(r+1) ≤ #{z | phase f S z ≠ phase g L (ρ z)} +
      M*editCharge n k a b #S #L (Noise.edits (π ∘ E.write (T a)) f)
        (Noise.edits (σ ∘ E.write (T b)) g) := by
  rcases he.lt_or_gt with h|h
  · obtain ⟨i,hi⟩ := hl
    have hh := (sites_price A B ρ q hc i).2
    have hm (z : R) : ∃ Y : Dictionary (n+k+2) k,
        Matched (line i z) (ρ.symm ∘ line i z) Y := by
      let v := line i z
      let u := ρ.symm ∘ v
      have hu (x) : ρ (u x) = v x := ρ.apply_symm_apply _
      have hv := (vary_packed A B ρ q hc u v hu).2.trans (Nat.add_le_add_right
        (line_varies B i z) _)
      obtain ⟨Y,hY⟩ := matched A B ρ q hc u v hu hv
      exact ⟨Y,hY.symm⟩
    apply ((hT.separated h).noisy_mass hσ hπ.2 L S hi ρ.symm hh hm g f).trans
    apply Nat.add_le_add
    · apply card_le_card_of_injOn ρ.symm _ ρ.symm.injective.injOn
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [ρ.apply_symm_apply]
      exact Ne.symm (mem_filter.mp hz).2
    rw [editCharge,ite_eq_right (not_lt_of_ge h.le)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (le_min (card_le_card inter_subset_left) ((card_le_card inter_subset_right).trans hh))) _)
  obtain ⟨i,hi⟩ := hs
  have hh := (sites_price A B ρ q hc i).1
  have hm (z : R) : ∃ Y : Dictionary (n+k+2) k, Matched (line i z) (ρ ∘ line i z) Y :=
    matched A B ρ q hc _ _ (fun _ => rfl) ((line_varies A i z).trans (Nat.le_add_right _ k))
  apply ((hT.separated h).noisy_mass hπ hσ.2 S L hi ρ hh hm f g).trans
  apply Nat.add_le_add_left
  rw [editCharge,ite_eq_left h]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (le_min (card_le_card inter_subset_left) ((card_le_card inter_subset_right).trans hh))) _)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
