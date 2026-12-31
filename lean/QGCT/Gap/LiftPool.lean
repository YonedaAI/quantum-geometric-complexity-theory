module

public import QGCT.Gap.LiftPoolGates

/-!
# Transfer of arbitrary simultaneous output pools at zero two-row cost

The decoder is common to every output. In the other direction all
comparison gates are shared. Since a batch must pay for each distinct
non-input output, the per-output overhead becomes a constant factor.
No factor proportional to the number of outputs is needed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting Balance

variable {k r b : ℕ}

def countPrice (k : ℕ) : SubmodPrice k 1 where
  value S := (paid S).card
  mono _ _ h := card_le_card (paid_mono h)
  free := by simp [paid_inputs]
  submod S T := by rw [paid_union,paid_inter,card_union_add_card_inter]
  step S _ _ _ := paid_step _ _

theorem outputs_paid (S : Pool k) (N : ℕ) :
    S.toFinset.card * N ≤ batchCost S N + k*N := by
  have hl : N*(paid S).card ≤ batchCost S N := by
    simpa only [countPrice,mul_one] using price_le_batch (countPrice k) Nat.one_pos S N
  have hu := Nat.mul_le_mul_right N (paid_size S)
  linarith only [hl,hu]

theorem embed_image (hr : k+4 ≤ 2^r) (S : Pool k) :
    (fun g => g ∘ decoder k r) '' embeddedPool r S = S := by
  rw [embeddedPool,Set.image_image]
  simp only [decode hr,Set.image_id']

theorem embedded_size (hr : k+4 ≤ 2^r) (S : Pool k) :
    (embeddedPool r S).toFinset.card = S.toFinset.card := by
  have hin : Function.Injective (embed (k := k) r) := by
    intro g h he
    rw [← decode hr g,he,decode hr]
  rw [← Set.ncard_eq_toFinset_card',← Set.ncard_eq_toFinset_card']
  exact Set.ncard_image_of_injective _ hin

theorem invisible (hr : k+4 ≤ 2^r) (S : Pool k) : profileCost 2 (embeddedPool r S) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply profileCost_le Trace.start
  rintro _ ⟨g,hg,rfl⟩
  exact (dual_hull (dual_inputs _)).mpr
    ⟨dual hr g,fun _ _ h => Bool.le_iff_imp.mp (mono hr g (h.le Set.Subset.rfl))⟩

theorem embedded_essential (hk : 2 ≤ k) (hr : k+4 ≤ 2^r) (S : Pool k) :
    ∀ h ∈ embeddedPool r S, FourCube.UsesEveryBit h ∧ Monotone h ∧ SelfDual h := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨essential hk hr g,mono hr g,dual hr g⟩

theorem embedded_lower (hr : k+4 ≤ 2^r) (S : Pool k) (N : ℕ) :
    batchCost S N ≤ batchCost (embeddedPool r S) N + N*(10*k+12) := by
  have hu := batch_substitution (decoder k r) (embeddedPool r S) N
  rw [embed_image hr,add_comm] at hu
  exact hu.trans (Nat.add_le_add_left ((batchCost_upper _ _).trans
    (Nat.mul_le_mul_left _ (decoder_cost _ _))) _)

theorem embedded_prices (hr : k+4 ≤ 2^r) (p : SubmodPrice k b) :
    ∃ q : SubmodPrice (k+(r+3)) b, ∀ S : Pool k,
      p.value S ≤ q.value (embeddedPool r S) + (10*k+12)*b := by
  refine ⟨pullback p (decoder k r),?_⟩
  intro S
  have hu := pullback_bound p (decoder k r) (embeddedPool r S)
  rw [embed_image hr,add_comm] at hu
  exact hu.trans (Nat.add_le_add_left ((p.value_le _).trans
    (Nat.mul_le_mul_right _ (decoder_cost _ _))) _)

theorem embedded_upper (S : Pool k) (N : ℕ) :
    batchCost (embeddedPool (bits k) S) N ≤
      batchCost S N + N*(77*k+180+11*S.toFinset.card) := by
  apply (Post.batch (post_all (bits k) S) N).trans
  rw [embedded_size (bits_enough k)]
  have hl : 5*k+36*halfway (bits k) ≤ 77*k+180 := by have := half_bound k; omega
  have hu := (shared_batch (bits_enough k) S N).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left N hl) _)
  rw [Nat.mul_add N (77*k+180),mul_comm 11,← add_assoc (batchCost S N)]
  exact Nat.add_le_add_right hu _

theorem embedded_factor (S : Pool k) (N : ℕ) :
    batchCost (embeddedPool (bits k) S) N ≤ 12*batchCost S N + N*(88*k+180) := by
  apply (embedded_upper S N).trans
  linarith only [outputs_paid S N]


end QGCT.Gap.Slices.Lift
