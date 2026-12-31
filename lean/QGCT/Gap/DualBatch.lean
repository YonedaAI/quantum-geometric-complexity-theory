module

public import QGCT.Gap.DualRun

/-!
# A paired inequality for every finite two-row batch

Lift a complete execution in both orientations. The total cost of
the two lifted executions is at most twice the original cost less
one per output copy when the target breaks self-duality. All reserve
states are restored in both lifts.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n N g d : ℕ} {S : Pool n} {A B Z : Multiset (Pool n)}

theorem extended_run (h : Run (invariantRules n 2) A B g) :
    ∃ c : Bool → ℕ,
      (∀ a, Run (invariantRules (n+1) 2) (A.map (extended a)) (B.map (extended a)) (c a)) ∧
      (∀ a, c a ≤ g) ∧ c false + c true + asymCount B ≤ 2*g + asymCount A := by
  induction h with
  | refl => exact ⟨fun _ => 0,fun _ => .refl _,fun _ => le_rfl,by simp⟩
  | cons m hm U _ ih =>
    obtain ⟨c,hc,hl,hq⟩ := extended_move hm
    obtain ⟨e,he,hu,hv⟩ := ih
    refine ⟨fun a => c a+e a,fun a => ?_,fun a => Nat.add_le_add (hl a) (hu a),?_⟩
    · specialize he a
      rw [Multiset.map_add] at he ⊢
      exact ((hc a).right _).trans he
    rw [asymCount_add] at hv ⊢
    dsimp only
    omega

theorem extended_output (a : Bool)
    (h : Run (invariantRules (n+1) 2) ((Z+N • {∅}).map (extended a))
      ((Z+N • {S}).map (extended a)) g) :
    Run (invariantRules (n+1) 2) (Z.map (extended a)+N • {∅})
      (Z.map (extended a)+N • {dualSystem a S}) g := by
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,extended_empty] at h
  have hs := ((visible_run 2 (seed_run (n+1))).smul N).left (Z.map (extended a))
  have ht := ((visible_run 2 (discard_run
    (show dualSystem a S ⊆ extended a S from Set.subset_union_right))).smul N).left (Z.map (extended a))
  simpa only [mul_zero,zero_add,add_zero] using (hs.trans h).trans ht

@[simp] theorem asymmetry_empty (n : ℕ) : asymmetry (∅ : Pool n) = 0 := by
  simp [asymmetry,DualPool]

theorem extended_reserve (h : Run (invariantRules n 2) (Z+N • {∅}) (Z+N • {S}) g) :
    ∃ c : Bool → ℕ,
      (∀ a, Run (invariantRules (n+1) 2) (Z.map (extended a)+N • {∅})
        (Z.map (extended a)+N • {dualSystem a S}) (c a)) ∧
      (∀ a, c a ≤ g) ∧ c false + c true + N*asymmetry S ≤ 2*g := by
  obtain ⟨c,hc,hl,hq⟩ := extended_run h
  refine ⟨c,fun a => extended_output a (hc a),hl,?_⟩
  simp only [asymCount_add,asymCount_nsmul,asymCount_single,asymmetry_empty,mul_zero] at hq
  omega

theorem dual_batch (S : Pool n) (N : ℕ) :
    (∀ a, invariantCost 2 (dualSystem a S) N ≤ invariantCost 2 S N) ∧
    invariantCost 2 (dualSystem false S) N + invariantCost 2 (dualSystem true S) N +
      N*asymmetry S ≤ 2*invariantCost 2 S N := by
  obtain ⟨c,hc,hl,hq⟩ := extended_reserve ((cost_spec (profile_access n 2 1 0) S N).left 0)
  simp only [Multiset.map_zero,zero_add] at hc
  have he (a) : invariantCost 2 (dualSystem a S) N ≤ c a := cost_le (hc a)
  exact ⟨fun a => (he a).trans (hl a),
    (Nat.add_le_add_right (Nat.add_le_add (he false) (he true)) _).trans hq⟩

theorem invariant_reserve_bound (h : Run (invariantRules n d) (Z+N • {∅}) (Z+N • {S}) g) :
    (N : ℝ)*invariantRate d S ≤ g := by
  obtain ⟨c,r,hr,he⟩ := run_mixed_iff.mp h
  simpa [invariantRate,he.symm] using hr.rate_bound 0 (by decide : 0 < 1)

theorem invariantCost_lower (d : ℕ) (S : Pool n) (N : ℕ) :
    (N : ℝ)*invariantRate d S ≤ invariantCost d S N :=
  invariant_reserve_bound ((cost_spec (profile_access n d 1 0) S N).left 0)

theorem invariantRate_nonneg (d : ℕ) (S : Pool n) : 0 ≤ invariantRate d S := by
  obtain ⟨b,_,p,_,he,_⟩ := invariant_certificate d S
  rw [← he]
  positivity

theorem dual_rates (S : Pool n) :
    (∀ a, invariantRate 2 (dualSystem a S) ≤ invariantRate 2 S) ∧
    invariantRate 2 (dualSystem false S) + invariantRate 2 (dualSystem true S) +
      asymmetry S ≤ 2*invariantRate 2 S := by
  obtain ⟨Z,k,g,r,hk,hr,he,_⟩ := invariant_execution 2 S
  obtain ⟨c,hc,hl,hq⟩ := extended_reserve hr.erase
  have hh (a) := invariant_reserve_bound (hc a)
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · intro a
    apply le_of_mul_le_mul_left _ hp
    rw [he]
    exact (hh a).trans (Nat.cast_le.mpr (hl a))
  apply le_of_mul_le_mul_left _ hp
  have hu : (c false : ℝ)+c true+(k : ℝ)*asymmetry S ≤ 2*g := by exact_mod_cast hq
  linarith only [hu,he,hh false,hh true]

end QGCT.Gap.Slices
