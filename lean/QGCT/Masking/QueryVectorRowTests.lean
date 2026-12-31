module

public import QGCT.Masking.QueryVectorDictionary

/-!
# Counting near-solutions of arbitrary row constraints with at most half the alphabet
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

variable {r : ℕ}

/-- Every row constraint admits at most half the possible output symbols. -/
def Half (P : BitString j → BitString j → Prop) :=
  ∀ x, #{z | P x z} ≤ 2^(j-1)

def exceptions (P : BitString j → BitString j → Prop) (U : Payload j) :=
  #{x | ¬P x (U x)}

def near (P : BitString j → BitString j → Prop) (r : ℕ) :=
  univ.filter fun U : Payload j => exceptions P U ≤ r

def apertures (A : BitString j → Finset (BitString j)) (g : BooleanFunction j)
    (x : BitString j) := if g x then univ \ A x else A x

theorem apertures_count (A : BitString j → Finset (BitString j))
    (h : ∀ x, #(A x) = 2^(j-1)) (g : BooleanFunction j) :
    #(Fintype.piFinset (apertures A g)) ≤ 2^((j-1)*2^j) := by
  rw [Fintype.card_piFinset]
  apply le_trans (b:=∏ _ : BitString j, (2^(j-1) : ℕ))
  · apply Finset.prod_le_prod
    intro x _
    by_cases he : g x
    · rw [apertures,ite_eq_left he,card_sdiff_of_subset (subset_univ _),card_univ,rows,h]
      have hh : 2^j ≤ 2^(j-1)*2 := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [apertures,he,h]
  rw [prod_const,card_univ,rows,pow_mul]

/-- Enlarge each accepted fibre to half the alphabet. Once the error
locations for the enlarged tests are fixed, every row still has at
most half the possible symbols, even on an erroneous row. -/
theorem near_count {P : BitString j → BitString j → Prop} (h : Half P)
    (hr : r≤2^j) (hl : 2^j≤2^l*r) :
    #(near P r) ≤ 2^((j-1)*2^j + (l+2)*r) := by
  have hw : 2^(j-1) ≤ #(univ : Finset (BitString j)) := by
    rw [card_univ,rows]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  choose A hA _ ha using (fun x =>
    exists_subsuperset_card_eq (subset_univ _) (h x) hw)
  let B := neighborhood (Noise.emptyTable j) r
  have hs : near P r ⊆ B.biUnion fun g => Fintype.piFinset (apertures A g) := by
    intro U hU
    let g := fun x => decide (U x ∉ A x)
    refine mem_biUnion.mpr ⟨g,neighborhood_mem _ _ ?_,Fintype.mem_piFinset.mpr ?_⟩
    · apply le_trans _ (mem_filter.mp hU).2
      apply card_le_card
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hx).2 ?_⟩
      have ht := hA x (mem_filter.mpr ⟨mem_univ _,he⟩)
      simp [g,Noise.emptyTable,ht]
    intro x
    by_cases hx : U x ∈ A x <;> simp [g,apertures,hx]
  apply (card_le_card hs).trans
  apply (card_biUnion_le.trans (sum_le_sum (fun g _ => apertures_count A ha g))).trans
  rw [sum_const,nsmul_eq_mul,pow_add,mul_comm _ (2^((j-1)*2^j))]
  exact Nat.mul_le_mul_left _ (small_ball _ hr hl)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
