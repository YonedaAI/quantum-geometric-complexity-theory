module

public import QGCT.Masking.SubsetSelection

/-!
# Universal families of unsigned queries without repeated positions

Use one scalar response for each selected subset. Equality of all
selected scalars is equivalent to equality of all entries of the
source tensor restricted to the original pools.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter

namespace Positions.Scalar

variable {n t B : ℕ} {F : Family n} {f g : BooleanFunction n}

def SubsetReconstructs (B t : ℕ) (F : Family n) : Prop :=
  ∀ f g, SubsetSame F t f g → ∀ H : BooleanFunction n → Prop, H g →
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f

theorem enumerate_injective (U : Pool n) : Function.Injective (distinct U).2 :=
  Subtype.val_injective.comp U.equivFin.symm.injective

theorem measured_subset (h : Measured F t f g) : SubsetSame F t f g :=
  fun U hu => (subset_iff U t f g).mpr (h U hu) U (Subset.refl _)

theorem subset_menu (F : Family n) (t : ℕ) :
    ∃ G : Family n, G.card ≤ F.card*subsetCount n t ∧
      (∀ V ∈ G, ∃ U ∈ F, V ⊆ U) ∧
      ∀ f g, SubsetSame G t f g ↔ Measured F t f g := by
  classical
  choose Q hq hs he using fun U : Pool n => select_subsets U t
  let G := F.biUnion Q
  have hh (V : Pool n) (hv : V ∈ G) : ∃ U ∈ F, V ⊆ U := by
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp hv
    exact ⟨U,hu,hs U V h⟩
  refine ⟨G,card_biUnion_le.trans ?_,hh,fun f g => ⟨?_,?_⟩⟩
  · simpa using sum_le_sum (s := F) fun U _ => hq U
  · intro hm U hu
    exact he U f g fun V h => hm V (mem_biUnion.mpr ⟨U,hu,h⟩)
  intro hm V hv
  obtain ⟨U,hu,h⟩ := hh V hv
  exact (subset_iff U t f g).mpr (hm U hu) V h

theorem SubsetReconstructs.tensor (hr : SubsetReconstructs B t F) :
    TensorReconstructs B t F := fun f g hm => hr f g (measured_subset hm)

theorem SubsetReconstructs.size_le (hr : SubsetReconstructs B t F) (hm : SubsetSame F t f g) :
    size f ≤ reconstruction n B (size g) := by
  obtain ⟨v,rfl⟩ := hr _ _ hm (Small (size g)) le_rfl
  exact ensemble_bound v

theorem SubsetReconstructs.price_le (hr : SubsetReconstructs B t F) (hm : SubsetSame F t f g) :
    batchSize f ≤ reconstruction n B (batchSize g) := by
  obtain ⟨v,rfl⟩ := hr _ _ hm (Cheap (batchSize g)) (Nat.le_ceil _)
  exact Nat.ceil_le.mpr (batch_ensemble v)

def LinearOrder (a t : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ᶠ n in atTop, t n ≤ K * (a n + n)

theorem linear_half_order (a : ℕ → ℕ) : LinearOrder a halfOrder := by
  refine ⟨2,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (order_bound n).trans (by omega)

theorem subset_select {a h t : ℕ → ℕ} {P : Pools} (hw : Within a h P)
    (ht : LinearOrder a t) :
    ∃ Q : Pools, Within a h Q ∧
      ∀ n f g, SubsetSame (Q n) (t n) f g ↔ Measured (P n) (t n) f g := by
  obtain ⟨⟨A,hA⟩,hc⟩ := hw
  obtain ⟨K,hK⟩ := ht
  choose Q hq hs he using fun n => subset_menu (P n) (t n)
  refine ⟨Q,⟨⟨A+3+2*K,?_⟩,?_⟩,he⟩
  · filter_upwards [hA,hK,eventually_ge_atTop 1] with n hn ht h1
    apply ((hq n).trans (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ (draws_le h1)))).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  filter_upwards [hc] with n hn
  intro V hv
  obtain ⟨U,hu,h⟩ := hs n V hv
  exact (card_le_card h).trans (hn U hu)

end Positions.Scalar

end QGCT.Masking
