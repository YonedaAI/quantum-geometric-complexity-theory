module

public import QGCT.Gap.DenRealize

/-!
# Exponential first exact batch size with a budget-one optimal price

Each designated triangle gets weight one. Every helper is
incident to at most one such triangle, so the ordinary
coverage price at gate budget one is feasible. Even with
arbitrary restored reserves, a batch at this price has
size divisible by the full exponential factor.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

variable {u : Pairs n} {x y z : Fin n} {ι : Type} [Fintype ι]

namespace Packing

variable {code : Fin n → Fin n → Option ι} {a : ι → Face n}

def distinguished (a : ι → Face n) : Family n :=
  univ.image fun i => (a i).triple

def mark (a : ι → Face n) (T : Triple n) : ℕ := if T ∈ distinguished a then 1 else 0

variable (h : Packing code a F)
include h

theorem contained : distinguished a ⊆ F := by
  intro T ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact h.included i

theorem mark_sum : ∑ T ∈ F, mark a T = Fintype.card ι := by
  unfold mark
  rw [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr h.contained,distinguished,
    card_image_of_injective _ h.injective,card_univ]

theorem feasible : Capacity F 1 (mark a) := by
  intro D
  rw [pairLoad_eq]
  unfold mark
  rw [sum_boole,Nat.cast_id]
  apply card_le_one.mpr
  intro T ht U hu
  obtain ⟨ht,hm⟩ := mem_filter.mp ht
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  obtain ⟨j,_,rfl⟩ := mem_image.mp hn
  rw [h.single (mem_filter.mp ht).2 (mem_filter.mp hu).2]

theorem unit_price :
    ∃ p : SubmodPrice n 1, p.value (outputs F) = F.card + Fintype.card ι :=
  ⟨h.feasible.price,by rw [h.feasible.price_value,h.mark_sum,one_mul]⟩

end Packing

namespace Chain

def totalCost (k : ℕ) := (requests k).card + Fintype.card (Index k)

theorem integral (k : ℕ) :
    ∃ p : SubmodPrice (Size k) 1, p.value (outputs (requests k)) = totalCost k :=
  (packing k).unit_price

theorem maximum (k : ℕ) : maximumPrice (outputs (requests k)) = totalCost k := by
  obtain ⟨p,hp⟩ := integral k
  obtain ⟨u,hu⟩ := full k
  apply le_antisymm
  · have he := hu.covers.scaled_upper
    have hm : (u.card:ℝ) ≤ ↑(2^k:ℕ) * Fintype.card (Index k) := by exact_mod_cast hu.bound
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(2^k:ℕ) by positivity)
    rw [totalCost,Nat.cast_add,mul_add]
    exact he.trans (add_le_add le_rfl hm)
  simpa [hp] using price_le_maximum p Nat.one_pos (outputs (requests k))

theorem period (k N : ℕ) :
    batchCost (outputs (requests k)) N = N * totalCost k ↔ 2^k ∣ N := by
  rw [← exact_cover]
  constructor
  · intro he
    obtain ⟨u,hu,hc⟩ := batch_lower (requests k) N
    rw [he,totalCost,Nat.mul_add] at hc
    exact ⟨u,hu,by omega⟩
  rintro ⟨u,hu⟩
  obtain ⟨p,hp⟩ := integral k
  have hl := price_le_batch p Nat.one_pos (outputs (requests k)) N
  rw [hp,Nat.mul_one] at hl
  refine le_antisymm (hu.covers.upper.trans ?_) hl
  rw [totalCost,Nat.mul_add]
  exact Nat.add_le_add_left hu.bound _

theorem reserve (k R N : ℕ) :
    (Slices.Cut.reserveCost (outputs (requests k)) R N:ℝ) =
      N * maximumPrice (outputs (requests k)) ↔ 2^k ∣ N := by
  rw [Polarity.reserve_original,maximum,← Nat.cast_mul,Nat.cast_inj,period]

theorem outputs_size (F : Family n) : Nat.card (outputs F) = F.card := by
  change Nat.card (target '' (F : Set (Triple n))) = _
  rw [Nat.card_coe_set_eq,Set.ncard_image_of_injective _ target_injective,Set.ncard_coe_finset]

theorem exponential (k : ℕ) :
    ∃ F : Family (17*k+4), Nat.card (outputs F) ≤ 24*k+2 ∧
      maximumPrice (outputs F) = ↑(F.card + (11*k+1) : ℕ) ∧
      (∃ p : SubmodPrice (17*k+4) 1, (p.value (outputs F):ℝ) = maximumPrice (outputs F)) ∧
      ∀ R N : ℕ, ((Slices.Cut.reserveCost (outputs F) R N:ℝ) = N * maximumPrice (outputs F) ↔
        2^k ∣ N) := by
  obtain ⟨p,hp⟩ := integral k
  refine ⟨requests k,?_,?_,⟨p,?_⟩,reserve k⟩
  · rw [outputs_size]; exact request_size k
  · rw [maximum,totalCost,index_size]
  rw [hp,maximum]

end Chain

end QGCT.Gap.Cover.Separate
