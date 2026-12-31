module

public import QGCT.Masking.ScalarList

/-!
# Replacing a family of restricted tensors by scalar responses

For each pool a fixed list of unsigned probes recovers precisely the
restricted tensor. The number of probes is at most 2·2^n+1 per pool.
For an arbitrary collection of probes its support pools always measure
at least as much as its scalar responses.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting

namespace Positions.Scalar

variable {n t B : ℕ} {f g : BooleanFunction n} {Q : Collection n} {F : Family n}

def pools (Q : Collection n) : Family n := Q.image support

def Reconstructs (B t : ℕ) (Q : Collection n) : Prop :=
  ∀ f g, Same Q t f g → ∀ H : BooleanFunction n → Prop, H g →
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f

theorem value_eq (h : Measured F t f g) {q : Query n} {U : Pool n}
    (hu : U ∈ F) (hq : support q ⊆ U) : value q t f = value q t g := by
  rw [value,value,response_contraction,response_contraction]
  exact sum_congr rfl fun p _ => congrArg (_ * ·)
    (h U hu _ fun i => hq (mem_image_of_mem _ (mem_univ (p i))))

theorem same_of_measured (h : Measured (pools Q) t f g) : Same Q t f g :=
  fun _ hq => value_eq h (mem_image_of_mem _ hq) (Subset.refl _)

theorem scalarize (F : Family n) (t : ℕ) :
    ∃ Q : Collection n, Q.card ≤ F.card * draws n ∧
      (∀ q ∈ Q, ∃ U ∈ F, q.1 ≤ 4*t*U.card ∧ support q ⊆ U) ∧
      ∀ f g, Same Q t f g ↔ Measured F t f g := by
  classical
  choose Q hq hs he using fun U : Pool n => scalarize_pool U t
  let P := F.biUnion Q
  have hh (q : Query n) (hp : q ∈ P) :
      ∃ U ∈ F, q.1 ≤ 4*t*U.card ∧ support q ⊆ U := by
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp hp
    exact ⟨U,hu,hs U q h⟩
  refine ⟨P,card_biUnion_le.trans ?_,hh,fun f g => ⟨?_,?_⟩⟩
  · simpa using sum_le_sum (s := F) fun U _ => hq U
  · intro hm U hu
    exact he U f g fun q h => hm q (mem_biUnion.mpr ⟨U,hu,h⟩)
  intro hm q hp
  obtain ⟨U,hu,_,h⟩ := hh q hp
  exact value_eq hm hu h

theorem compress (hr : TensorReconstructs B t F) :
    ∃ Q : Collection n, Q.card ≤ F.card * draws n ∧
      (∀ q ∈ Q, ∃ U ∈ F, q.1 ≤ 4*t*U.card ∧ support q ⊆ U) ∧
      Reconstructs B t Q := by
  obtain ⟨Q,hq,hs,he⟩ := scalarize F t
  exact ⟨Q,hq,hs,fun f g hm => hr f g ((he f g).mp hm)⟩

theorem Reconstructs.tensor (hr : Reconstructs B t Q) :
    TensorReconstructs B t (pools Q) :=
  fun f g h => hr f g (same_of_measured h)

theorem Reconstructs.size_le (hr : Reconstructs B t Q) (h : Same Q t f g) :
    size f ≤ reconstruction n B (size g) := by
  obtain ⟨v,rfl⟩ := hr _ _ h (Small (size g)) le_rfl
  exact ensemble_bound v

theorem Reconstructs.price_le (hr : Reconstructs B t Q) (h : Same Q t f g) :
    batchSize f ≤ reconstruction n B (batchSize g) := by
  obtain ⟨v,rfl⟩ := hr _ _ h (Cheap (batchSize g)) (Nat.le_ceil _)
  exact Nat.ceil_le.mpr (batch_ensemble v)

end Positions.Scalar

end QGCT.Masking
