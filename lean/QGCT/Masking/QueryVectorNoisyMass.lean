module

public import QGCT.Masking.QueryVectorNoisyLine

/-!
# Amplification with additive edits and no dependence on the total number of slots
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

variable [Fintype I]

theorem slot_edits (ρ : Equiv.Perm R) (L : Finset I) (g₀ g : BooleanFunction n) :
    #{z | ∃ j∈L, g₀ (ρ z j) ≠ g (ρ z j)} ≤
      (2^n)^(Fintype.card I-1)*(#L*Noise.edits g₀ g) := by
  let E := fun i : I => univ.filter fun z : R => g₀ (z i) ≠ g (z i)
  have he (i : I) : #(E i) = (2^n)^(Fintype.card I-1)*Noise.edits g₀ g :=
    slot_mass i (fun x => g₀ x ≠ g x)
  apply le_trans (b:=#(L.biUnion E))
  · apply card_le_card_of_injOn ρ _ ρ.injective.injOn
    intro z hz
    obtain ⟨i,hi,ht⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  apply card_biUnion_le.trans
  simp only [he,sum_const,nsmul_eq_mul,Nat.cast_id]
  exact le_of_eq (by ring)

theorem Separated.noisy_mass (h : Separated E k r U V)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : Cheap k σ)
    (S T : Finset I) {i : I} (hi : i∈S) (ρ : Equiv.Perm R)
    (hc : #(sites i ρ) ≤ n+k)
    (hm : ∀ z, ∃ Y : Dictionary (n+k+2) k, Matched (line i z) (ρ ∘ line i z) Y)
    (f g : BooleanFunction n) :
    let M := (2^n)^(Fintype.card I-1)
    M*(r+1) ≤ #{z | phase f S z ≠ phase g T (ρ z)} +
      M*(Noise.edits (π ∘ E.write U) f + #(T ∩ sites i ρ)*Noise.edits (σ ∘ E.write V) g) := by
  let L := T ∩ sites i ρ
  let D := fun z => phase f S z ≠ phase g T (ρ z)
  let F := fun z : R => (π ∘ E.write U) (z i) ≠ f (z i)
  let G := fun z : R => ∃ j∈L, (σ ∘ E.write V) (ρ z j) ≠ g (ρ z j)
  have hd : (2^n)^(Fintype.card I-1)*(r+1) ≤ #{z | D z ∨ F z ∨ G z} := by
    apply mass i
    intro z
    obtain ⟨Y,hY⟩ := hm z
    have hl : T ∩ varyingSites (ρ ∘ line i z) ⊆ L :=
      inter_subset_inter (by rfl) (vary_in_sites i ρ z)
    have hh := h.noisy_line hπ hσ S T L hi hY hl
      ((card_le_card inter_subset_right).trans hc) f g
    simpa only [D,F,G,Function.comp_apply,line_at] using hh
  apply hd.trans
  have hh : (univ.filter fun z => D z ∨ F z ∨ G z) ⊆
      univ.filter D ∪ (univ.filter F ∪ univ.filter G) := by
    intro z hz
    simpa using hz
  apply ((card_le_card hh).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  rw [mul_add]
  apply (card_union_le ..).trans
  exact Nat.add_le_add (slot_mass i (fun x => (π ∘ E.write U) x ≠ f x)).le (slot_edits ρ L _ _)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
