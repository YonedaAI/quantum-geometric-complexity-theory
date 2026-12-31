module

public import QGCT.Gap.LiftRead
public import QGCT.BooleanSemantics.ProfileDensity

/-!
# Near-Shannon lower bounds inside every two-row class

Start with the shared DAG counting bound and remove one additional
exceptional set for the common price. Injectivity counts actual
Boolean functions. Every member carries both lower bounds at once.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube BooleanSemantics

variable {n k : ℕ} {f : BooleanFunction (n+1)}

def population (k : ℕ) := 2^(2^k) - 2^(3*2^(k-2)) - (k + 2^(2^k/2))

theorem population_lower (hk : 10 ≤ k) : 2^(2^k-1) ≤ population k := by
  have h₁ : 2^k = 4*2^(k-2) := by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_add,show 2+(k-2) = k by omega]
  have h₂ : 2 ≤ 2^(k-2) := le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h₃ : k ≤ 2^(2^k/2) := by
    have hu := Balance.square_le_pow (show 4 ≤ k by omega)
    have hv : k ≤ 2^k/2 := by
      have : 2*k ≤ k^2 := by nlinarith
      omega
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hv)
  have h₄ : 2^(2^k/2+1) ≤ 2^(3*2^(k-2)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₅ : 2^(3*2^(k-2)+1) ≤ 2^(2^k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₆ : 2^(2^k) = 2^(2^k-1)*2 := by rw [← pow_succ,show 2^k-1+1 = 2^k by omega]
  rw [pow_succ] at h₄ h₅
  unfold population
  omega

theorem abundance (hf : UsesEveryBit f) (hk : 10 ≤ k) :
    ∃ (q : SubmodPrice (width n k) (Balance.budget k)) (T : Finset (BooleanFunction (width n k))),
      population k ≤ T.card ∧ ∀ h ∈ T, member f _ h ∧
        2^k/(4*k) < complexity interpretation (single h) + (10*k+15) ∧
        Balance.width k * Balance.budget k ≤
          4*(q.value {h} + (10*k+13)*Balance.budget k) := by
  obtain ⟨q,hq⟩ := lift_near_sqrt hf hk
  let bad := univ.filter fun g : BooleanFunction k =>
    4*(q.value {transfer f g} + (10*k+13)*Balance.budget k) <
      Balance.width k * Balance.budget k
  let U := (hardBases k).toFinset
  have hu : 2^(2^k) - 2^(3*2^(k-2)) ≤ U.card := by
    simpa only [U,Set.ncard_eq_toFinset_card'] using hardBases_card (by omega : 8 ≤ k)
  have ht : population k ≤ (U \ bad).card :=
    (tsub_le_tsub hu hq).trans (le_card_sdiff bad U)
  refine ⟨q,(U \ bad).image (transfer f),?_,?_⟩
  · rw [card_image_of_injective _ (transfer_injective hf)]
    exact ht
  intro h hh
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hh
  obtain ⟨hu,hb⟩ := mem_sdiff.mp hg
  have hhard : g ∈ hardBases k := Set.mem_toFinset.mp hu
  have hc : 2^k/(4*k) < complexity interpretation (single g) := by
    by_contra! he
    obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single g)
    exact hhard (Boolean.mem_computableFunctions.mpr ⟨c,hc,hs.trans_le he⟩)
  exact ⟨⟨transfer_essential hf (by omega) g,⟨sameClass f g⟩⟩,
    hc.trans_le (shared_gate_bounds hf g).1,
    le_of_not_gt (fun he => hb (mem_filter.mpr ⟨mem_univ _,he⟩))⟩


end QGCT.Gap.Slices.Lift
