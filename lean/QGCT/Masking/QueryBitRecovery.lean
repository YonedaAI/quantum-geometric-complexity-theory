module

public import QGCT.Masking.QueryBitReadout

/-!
# One bit suffices for finite majority reconstruction

Agreement at every threshold of a single prescribed list length already
gives exact majority reconstruction. Only the implication from a high
value for the target to a high value for the competitor is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting

namespace Coherent.Binary

open Amplifier
open scoped Classical

variable {n m t B : ℕ} {A : Meter} {d ε : ℝ} {f g : BooleanFunction n}

theorem compares_symm (h : Compares A f g t B m ε) : Compares A g f t B m ε := by
  intro u z hz
  rw [abs_sub_comm]
  exact h u z hz

theorem Readout.agrees (ha : Readout A d) (h : Agreement f g (2*t)) (he : 0 ≤ ε) :
    Compares A f g t B m ε := by
  intro u z _
  rw [ha.gap]
  simp only [Probe.Below,labelled_gain,response_eq h u z,iff_self,ite_true]
  exact he

theorem Readout.full (ha : Readout A d) (he : d ≤ ε) : Compares A f g t B m ε := by
  intro u z _
  rw [ha.gap]
  split
  · exact ha.1.trans he
  exact he

theorem Readout.recovers (ha : Readout A d) (he : ε < d)
    (h : Compares A f g t B (Amplifier.width n B) ε) (hB : 0 < B) (hr : Resolves n B t) :
    ∃ v : Fin (Game.samples B n) → Candidate (family g), majority (fun i => vote (v i)) = f := by
  apply (Amplifier.alternative (family_card g) (fun w => Or.inr ⟨w,rfl⟩) hB hr f).resolve_right
  rintro ⟨z,hz,hh⟩
  unfold Amplifier.width at h
  have hu := h f z hz
  have hl : (labelled f z).Below g t := by
    rw [Probe.Below,labelled_gain]
    exact hh g (Or.inl rfl)
  have hn : ¬ ((labelled f z).Below f t ↔ (labelled f z).Below g t) :=
    fun h' => labelled_high f z (h'.mpr hl)
  rw [ha.gap,ite_eq_right hn] at hu
  exact he.not_ge hu

theorem Readout.transfer (ha : Readout A d) (he : ε < d)
    (h : Compares A f g t B (Amplifier.width n B) ε) (hB : 0 < B) (hr : Resolves n B t) :
    size f ≤ reconstruction n B (size g+6*(n+1)) ∧
    batchSize f ≤ reconstruction n B (batchSize g+6*(n+1)) := by
  obtain ⟨v,rfl⟩ := ha.recovers he h hB hr
  have hs (u) (hu : family g u) : Moments.Small (size g+6*(n+1)) u := by
    rcases hu with rfl|⟨w,rfl⟩
    · exact Nat.le_add_right _ _
    exact character_small (Nat.le_add_left _ _) _
  have hp (u) (hu : family g u) : Cheap (batchSize g+6*(n+1)) u := by
    rcases hu with rfl|⟨w,rfl⟩
    · exact Nat.ceil_le.mp (Nat.le_add_right (batchSize u) _)
    exact character_cheap (Nat.le_add_left _ _) _
  exact ⟨ensemble_bound (s := size g+6*(n+1)) (fun i =>
    (⟨(v i).1.val,hs _ (v i).1.property⟩,(v i).2)),
    Nat.ceil_le.mpr (batch_ensemble (s := batchSize g+6*(n+1)) (fun i =>
      (⟨(v i).1.val,hp _ (v i).1.property⟩,(v i).2)))⟩

end Coherent.Binary

end QGCT.Masking
