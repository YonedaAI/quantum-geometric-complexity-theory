module

public import QGCT.Masking.QueryVectorVolume

/-!
# Only the trace of the exceptional set on the hidden face is charged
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

def traces (φ : BitString j → BitString n) (k r : ℕ) :=
  (weak n k r).image (fun g => g ∘ φ)

def traceLoss (n k r l : ℕ) := n+1+classExponent n k+(l+2)*r

theorem trace_count (hφ : Function.Injective φ) (hr : r≤2^j) (hl : 2^j≤2^l*r) (k : ℕ) :
    (traces φ k r).ncard ≤ 2^traceLoss n k r l := by
  let C := {g : BooleanFunction n | Cheap k g}
  let Z := (univ : Finset (BitString n × Bool)) ×ˢ C.toFinset
  let v := fun z : (BitString n × Bool) × BooleanFunction n =>
    neighborhood (Variant z.2 z.1.1 z.1.2 ∘ φ) r
  have hh : traces φ k r ⊆ (Z.biUnion v : Set (BooleanFunction j)) := by
    rintro _ ⟨f,hf,rfl⟩
    by_contra hn
    apply hf
    intro a b g hg
    rw [variant_edits] at hg
    have he : Noise.edits (f ∘ φ) (Variant g a b ∘ φ) ≤ r := by
      apply le_trans _ hg
      apply card_le_card_of_injOn φ _ hφ.injOn
      exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have hc : (k:ℝ) < maximumPrice {g} := lt_of_not_ge fun ht =>
      hn (mem_biUnion.mpr ⟨((a,b),g),mem_product.mpr ⟨mem_univ _,Set.mem_toFinset.mpr ht⟩,
        neighborhood_mem _ _ he⟩)
    exact ⟨Nat.cast_lt (α:=ℝ) |>.mp (hc.trans_le (maximum_complexity _)),hc⟩
  apply (Set.ncard_mono hh).trans
  rw [Set.ncard_coe_finset]
  apply (card_biUnion_le.trans (sum_le_sum (fun _ _ => small_ball _ hr hl))).trans
  rw [sum_const,nsmul_eq_mul,traceLoss,pow_add,pow_add]
  apply Nat.mul_le_mul_right
  rw [show #Z = 2^(n+1) * Fintype.card C by
    simp [Z,BitString,pow_succ,Set.toFinset_card]]
  exact Nat.mul_le_mul_left _ (class_card ..)

theorem failure_trace (φ : BitString j → BitString n) (L : Set (BooleanFunction j))
    (hL : ∀ π ∈ L, SpreadOut π p) (k r : ℕ) :
    #(failures φ L k r) ≤ L.ncard * (traces φ k r).ncard * p^(2^j) := by
  let Z := L.toFinset ×ˢ (traces φ k r).toFinset
  let v (z : BooleanFunction j × BooleanFunction j) := univ.filter fun U : Payload j => z.1 ∘ U = z.2
  have hh : failures φ L k r ⊆ Z.biUnion v := by
    intro U hU
    obtain ⟨⟨π,g⟩,hz,hg⟩ := mem_biUnion.mp hU
    obtain ⟨hπ,hg'⟩ := mem_product.mp hz
    exact mem_biUnion.mpr ⟨(π,g ∘ φ),mem_product.mpr ⟨hπ,Set.mem_toFinset.mpr
      ⟨g,Set.mem_toFinset.mp hg',rfl⟩⟩,hg⟩
  apply (card_le_card hh).trans
  apply (card_biUnion_le.trans (sum_le_sum (fun z hz =>
    compose_count (hL _ (Set.mem_toFinset.mp (mem_product.mp hz).1)) _))).trans
  rw [sum_const,card_product,nsmul_eq_mul,Set.toFinset_card,Set.toFinset_card,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  exact le_rfl

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
