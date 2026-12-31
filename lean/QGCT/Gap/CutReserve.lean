module

public import QGCT.Gap.CutBatch
public import QGCT.Gap.Gates

/-!
# Allowing an exact number of auxiliary pools

An auxiliary multiset must be restored at the end. Its size is
fixed, and its contents may be arbitrary. Both restriction and
substitution preserve the number of auxiliary pools. The zero
auxiliary case is ordinary unrestricted batching.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

open Voting

variable {R N c : ℕ} {Z : Multiset (Pool n)} {U : Pool m}

/-- Minimum number of gates with exactly R reusable auxiliary pools. -/
def reserveCost (S : Pool n) (R N : ℕ) : ℕ :=
  sInf {c | ∃ Z : Multiset (Pool n), Z.card = R ∧
    Run (rules n) (Z+N • {∅}) (Z+N • {S}) c}

theorem reserve_le (hz : Z.card = R) (h : Run (rules n) (Z+N • {∅}) (Z+N • {S}) c) :
    reserveCost S R N ≤ c := by
  apply Nat.sInf_le
  exact ⟨Z,hz,h⟩

theorem reserve_spec (S : Pool n) (R N : ℕ) :
    ∃ Z : Multiset (Pool n), Z.card = R ∧
      Run (rules n) (Z+N • {∅}) (Z+N • {S}) (reserveCost S R N) := by
  apply Nat.sInf_mem (s := {c | ∃ Z : Multiset (Pool n), Z.card = R ∧
    Run (rules n) (Z+N • {∅}) (Z+N • {S}) c})
  exact ⟨_,R • {∅},by simp, (produces_iff.mp (batchCost_spec _ _)).left _⟩

theorem reserve_upper (S : Pool n) (R N : ℕ) : reserveCost S R N ≤ batchCost S N :=
  reserve_le (Z := R • {∅}) (by simp) ((produces_iff.mp (batchCost_spec _ _)).left _)

@[simp] theorem reserve_zero (S : Pool n) (N : ℕ) : reserveCost S 0 N = batchCost S N := by
  apply le_antisymm (reserve_upper _ _ _)
  obtain ⟨Z,hz,h⟩ := reserve_spec S 0 N
  rw [Multiset.card_eq_zero.mp hz,zero_add,zero_add] at h
  exact batchCost_le (produces_iff.mpr h)

theorem reserve_mono (h : S ⊆ T) (R N : ℕ) : reserveCost S R N ≤ reserveCost T R N := by
  obtain ⟨Z,hz,hr⟩ := reserve_spec T R N
  simpa only [Nat.mul_zero,Nat.add_zero] using
    reserve_le hz (hr.trans (((discard_run h).smul N).left Z))

theorem reserve_lower (hρ : Simple ρ) (S : Pool n) (R N : ℕ) :
    reserveCost (project ρ S) R N + N*(paid ρ S).card ≤ reserveCost S R N := by
  obtain ⟨Z,hz,hr⟩ := reserve_spec S R N
  obtain ⟨c,hc,he⟩ := reduce_run (w := fun _ => 1) (b := 1) hρ le_rfl le_rfl hr
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,project_empty] at hc
  have hu := reserve_le (Z := Z.map (project ρ)) (by rw [Multiset.card_map,hz] : _ = R)
    (S := project ρ S) hc
  simp only [bill_add,bill_copies,paid_empty,card_empty,Nat.mul_zero,Nat.one_mul] at he
  omega

theorem reserve_substitute (φ : BitString n → BitString m) (U : Pool m)
    (h : Build ((fun f => f ∘ φ) '' U) S c) (R N : ℕ) :
    reserveCost S R N ≤ reserveCost U R N + N*(poolCost (coordinates φ)+c) := by
  let W := ready (coordinates φ)
  let V := (fun f => f ∘ φ) '' U
  obtain ⟨Z,hz,hr⟩ := reserve_spec U R N
  have hs := transport_run (φ := φ) (W := W) Set.subset_union_left hr
  have he : transport φ W ∅ = W := by simp [transport]
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,he] at hs
  have start : Run (rules n) {∅} {W} (poolCost W) := pool_run W
  have finish : Run (rules n) {transport φ W U} {S} c := by
    have hi : ready V ⊆ transport φ W U := by
      rintro f (hf|hf)
      · exact Or.inr hf
      exact Or.inl (Or.inr hf)
    simpa only [zero_add,add_zero] using
      (((discard_run hi).trans h).trans (discard_run Set.subset_union_left))
  have hu := reserve_le (Z := Z.map (transport φ W)) (by rw [Multiset.card_map,hz] : _ = R)
    (((start.smul N).left _).trans (hs.trans ((finish.smul N).left _)))
  have hw : poolCost W ≤ poolCost (coordinates φ) := by
    rw [← batchCost_one,← batchCost_one]
    exact Lift.batch_relative (by rw [Set.union_comm]; exact Set.Subset.rfl) _
  apply hu.trans
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_left N hw
  omega

end QGCT.Gap.Slices.Cut
