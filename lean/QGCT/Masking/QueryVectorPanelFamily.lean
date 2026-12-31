module

public import QGCT.Masking.QueryVectorPanelTests

/-!
# Compatible concentration, full rank tests, and simultaneous transfer in one family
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

open Tilt

variable {M : Finset (BitString j)} {E : Encoder n j} {C : Sheets E w}
    {u t : ℕ} {π σ : BooleanFunction j} {U V : Payload j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

set_option synthInstance.maxSize 4096

abbrev Trial (n j k d w : ℕ) :=
  (Frames n j d ⊕ Challenges n j d) ⊕ (AllTests n j k d ⊕ Faces n j k w)

def trial (C : Sheets E w) (V : Payload j) :
    Trial n j k d w → BitString j → BitString j → Prop :=
  Sum.elim (Sum.elim (rowTest E.embed V) (challenge E.embed V))
    (Sum.elim (allTest E V) (faceTest C V))

theorem trial_half (C : Sheets E w) (V : Payload j) (B : Trial n j k d w) :
    Half (trial C V B) := by
  rcases B with (P|P)|(P|P)
  · exact rowTest_half E.embed V P
  · exact challenge_half E.embed V P
  · exact all_half E V P
  exact face_half C V P

theorem trial_count (hj : j≤n) (hs : reserve n k ≤ d) :
    Fintype.card (Trial n j k d w) ≤ 2^(w+conflictCost n j d+2) := by
  unfold Trial
  rw [Fintype.card_sum,Fintype.card_sum,
    Fintype.card_sum (α:=AllTests n j k d),pow_add _ _ 2]
  have hh : Fintype.card (Frames n j d) ≤ 2^(w+conflictCost n j d) :=
    (frame_count ..).trans (Nat.pow_le_pow_right (by decide) (by unfold conflictCost;omega))
  have ht : Fintype.card (Challenges n j d) ≤ 2^(w+conflictCost n j d) :=
    (challenge_count ..).trans (Nat.pow_le_pow_right (by decide) (by unfold conflictCost;omega))
  have ha : Fintype.card (AllTests n j k d) ≤ 2^(w+conflictCost n j d) :=
    (all_count hj hs).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hf := faces_count (w:=w) hj hs
  omega

/-- The original transfer family and concentration in every sheet, with the same tuple. -/
structure Spread (C : Sheets E w) (M : Finset (BitString j)) (d k t u : ℕ)
    (T : Fin (m+1) → Payload j) : Prop extends Family E d k (radius t u) T where
  size : #M = span t u
  faces : Selected M t u (faceTest (k:=k) C) T

theorem spread (C : Sheets E w) (hj : 0<j) (hM : #M = span t u)
    (hs : reserve n k ≤ d) (hb : l + (w + conflictCost n j d + 2) < u) :
    ∃ T : Fin (2^l+1) → Payload j, Spread C M d k t u T := by
  have hi : 2^l * Fintype.card (Trial n j k d w) < 2^u := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (trial_count E.width_le hs))
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) hb
  obtain ⟨T,hT⟩ := choose_many hj hM (trial_half C) hi
  have hh (a b) (he : b<a) (i : Trial n j k d w) :
      radius t u < exceptions (trial C (T b) i) (T a) := by
    apply (hT.lower a b he i).trans_le
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  refine ⟨T,⟨⟨hT.first,?_⟩,?_⟩,hM,⟨hT.first,hT.outside,?_⟩⟩
  · exact fun a b h => ⟨fun i => hh a b h (.inl (.inl i)),fun i => hh a b h (.inl (.inr i))⟩
  · exact fun a b h i => hh a b h (.inr (.inl i))
  exact fun a b h i => hT.lower a b h (.inr (.inr i))


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
