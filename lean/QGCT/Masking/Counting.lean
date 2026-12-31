module

public import QGCT.Masking.SampleMatch
public import QGCT.Masking.EvaluationCircuit
public import QGCT.BooleanSemantics.ProfileDensity

/-!
# Large translated-moment classes and hard members

On exactly `k*m+m` input wires one explicit polynomial evaluation has
at least `2^(2^m)` different functions with identical translated samples
through order `k`. A counting lower bound applies to all but a bounded
number of these functions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.BooleanSemantics
open Cslib.Circuits.Boolean (interpretation)

variable {m n : ℕ}

/-- A simultaneous matching of all outputs on every bounded sample. -/
def SampleAgreement (f g : BooleanFunction n) (k : ℕ) : Prop :=
  ∀ ℓ ≤ k, ∀ xs : Fin ℓ → BitString n,
    ∃ e : Equiv.Perm (BitString n), Function.Involutive e ∧
      ∀ a i, f (shift a (xs i)) = g (shift (e a) (xs i))

theorem SampleAgreement.agreement {f g : BooleanFunction n} {k : ℕ}
    (h : SampleAgreement f g k) : Agreement f g k := by
  intro ℓ hk xs
  obtain ⟨e,_,he⟩ := h ℓ hk xs
  exact Fintype.sum_equiv e _ _ fun a => prod_congr rfl fun i _ => congrArg sign (he a i)

/-- The concrete family using the first bit of a field word. -/
def table (m : ℕ) [NeZero m] (k : ℕ) (f : BooleanFunction m) : BooleanFunction (k*m+m) :=
  masked (wordBasis m) 0 k f

theorem table_sample [NeZero m] (k : ℕ) (f g : BooleanFunction m) :
    SampleAgreement (table m k f) (table m k g) k := by
  intro ℓ hk xs
  obtain ⟨e,hi,_,he⟩ := exists_sample_match (wordBasis m) 0 f g hk xs
  exact ⟨e,hi,he⟩

theorem table_easy [NeZero m] (k : ℕ) :
    complexity interpretation (single (table m k (fun _ => false))) ≤ evalCost m k := by
  rw [table,masked_false]
  exact complexity_evaluationBit _ _ _

theorem table_injective [NeZero m] (k : ℕ) : Function.Injective (table m k) :=
  masked_injective _ _ _

theorem many_sample_matches (hm : 0 < m) (k : ℕ) :
    ∃ g : BooleanFunction (k*m+m), complexity interpretation (single g) ≤ evalCost m k ∧
      2 ^ (2 ^ m) ≤ {f : BooleanFunction (k*m+m) | SampleAgreement f g k}.ncard := by
  let _ : NeZero m := ⟨hm.ne'⟩
  refine ⟨_,table_easy k,?_⟩
  have hc : (Set.range (table m k)).ncard = 2 ^ (2 ^ m) := by
    rw [Set.ncard_range_of_injective (table_injective k)]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨f,rfl⟩
  exact table_sample k _ _

theorem many_moment_matches (hm : 0 < m) (k : ℕ) :
    ∃ g : BooleanFunction (k*m+m), complexity interpretation (single g) ≤ evalCost m k ∧
      2 ^ (2 ^ m) ≤ {f : BooleanFunction (k*m+m) | Agreement f g k}.ncard := by
  obtain ⟨g,hg,hc⟩ := many_sample_matches hm k
  exact ⟨g,hg,hc.trans (Set.ncard_mono fun _ h => SampleAgreement.agreement h)⟩

theorem hard_base_cost {f : BooleanFunction m} (hf : f ∈ hardBases m) :
    2 ^ m / (4*m) < complexity interpretation (single f) := by
  by_contra! he
  obtain ⟨c,hc,hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  exact hf (Boolean.mem_computableFunctions.mpr ⟨c,hc,hs.trans_le he⟩)

theorem table_hard [NeZero m] {f : BooleanFunction m} (hf : f ∈ hardBases m) (k : ℕ) :
    2 ^ m / (4*m) ≤ complexity interpretation (single (table m k f)) := by
  have hl := hard_base_cost hf
  have hu := complexity_le_masked_add_one (wordBasis m) 0 k f
  unfold table
  omega

theorem many_translated_collisions (hm : 8 ≤ m) (k : ℕ) :
    ∃ g : BooleanFunction (k*m+m), complexity interpretation (single g) ≤ evalCost m k ∧
      2 ^ (2 ^ m) - 2 ^ (3 * 2 ^ (m - 2)) ≤
        {f : BooleanFunction (k*m+m) | SampleAgreement f g k ∧
          2 ^ m / (4*m) ≤ complexity interpretation (single f)}.ncard := by
  let _ : NeZero m := ⟨by omega⟩
  refine ⟨_,table_easy k,?_⟩
  have hc := hardBases_card hm
  rw [← Set.ncard_image_of_injective _ (table_injective k)] at hc
  apply hc.trans
  apply Set.ncard_mono
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨table_sample k _ _,table_hard hf k⟩

theorem hard_bases_nonempty (hm : 8 ≤ m) : (hardBases m).Nonempty := by
  have h : 2 ^ m = 4 * 2 ^ (m - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show 2 + (m - 2) = m by omega]
  have hp : 3 * 2 ^ (m - 2) < 2 ^ m := by
    have : 0 < 2 ^ (m - 2) := by positivity
    omega
  exact (Set.ncard_pos (Set.toFinite (hardBases m))).mp ((Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hp)).trans_le
    (hardBases_card hm))

/-- A separation whenever the displayed lower bound exceeds the evaluation budget. -/
theorem exists_translated_gap (hm : 8 ≤ m) (k : ℕ) :
    ∃ f g : BooleanFunction (k*m+m), Agreement f g k ∧
      complexity interpretation (single g) ≤ evalCost m k ∧
      2 ^ m / (4*m) ≤ complexity interpretation (single f) := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨f,hf⟩ := hard_bases_nonempty hm
  exact ⟨_,_,(table_sample k f _).agreement, table_easy k,table_hard hf k⟩

end QGCT.Masking
