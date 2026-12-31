module

public import QGCT.Gap.TupleCellsEquivalence

/-!
# Counting witnesses for terminal gates

A pair of distinct available helpers supplies two ordered
codes. One helper also has two codes, using a repeated
operand or a missing second operand. Each code can certify
one required terminal, and each genuinely new terminal gate
must have at least two certifying codes.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}


abbrev Code (n : ℕ) := BooleanFunction n × Option (BooleanFunction n)

def pairs (H U : Pool n) : Set (Code n) :=
  (H ∩ U) ×ˢ insert none (some '' (H ∩ U))

theorem pair_size (H U : Pool n) :
    (pairs H U).ncard = tally H U * (tally H U + 1) := by
  have hn : none ∉ some '' (H ∩ U) := by simp
  rw [pairs,Set.ncard_prod,Set.ncard_insert_of_notMem hn,
    Set.ncard_image_of_injective _ (Option.some_injective _)]
  rfl

theorem pairs_mono (H : Pool n) (h : U ⊆ V) : pairs H U ⊆ pairs H V := by
  have hi := Set.inter_subset_inter (Set.Subset.rfl (s:=H)) h
  exact Set.prod_mono hi (Set.insert_subset_insert (Set.image_mono hi))

theorem pairs_inter (H U V : Pool n) : pairs H (U ∩ V) = pairs H U ∩ pairs H V := by
  ext ⟨a,b⟩
  cases b <;> simp [pairs] <;> tauto

variable {f : Code n → BooleanFunction n}

def records (E H : Pool n) (f : Code n → BooleanFunction n) (U : Pool n) :=
  pairs H U ∩ f ⁻¹' (E ∩ U)

def hits (E H : Pool n) (f : Code n → BooleanFunction n) (U : Pool n) :=
  (records E H f U).ncard

theorem records_mono (E H : Pool n) (f : Code n → BooleanFunction n) (h : U ⊆ V) :
    records E H f U ⊆ records E H f V :=
  Set.inter_subset_inter (pairs_mono _ h)
    (Set.preimage_mono (Set.inter_subset_inter Set.Subset.rfl h))

theorem hits_mono (E H : Pool n) (f : Code n → BooleanFunction n) (h : U ⊆ V) :
    hits E H f U ≤ hits E H f V := Set.ncard_mono (records_mono _ _ _ h)

theorem hits_le (E H : Pool n) (f : Code n → BooleanFunction n) (U : Pool n) :
    hits E H f U ≤ tally H U * (tally H U + 1) :=
  (Set.ncard_mono Set.inter_subset_left).trans_eq (pair_size H U)

theorem hits_square (E H : Pool n) (f : Code n → BooleanFunction n) (U V : Pool n) :
    hits E H f U + hits E H f V ≤ hits E H f (U ∪ V) + hits E H f (U ∩ V) := by
  have he : records E H f (U ∩ V) = records E H f U ∩ records E H f V := by
    ext
    simp only [records,pairs_inter,Set.mem_inter_iff,Set.mem_preimage]
    tauto
  unfold hits
  rw [he,← Set.ncard_union_add_ncard_inter]
  exact Nat.add_le_add_right (Set.ncard_mono (Set.union_subset
    (records_mono _ _ _ Set.subset_union_left)
    (records_mono _ _ _ Set.subset_union_right))) _

def Certifies (E H : Pool n) (f : Code n → BooleanFunction n) : Prop :=
  ∀ S (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n), (∀ i, v i ∈ S) →
    applyGate o v ∈ E → applyGate o v ∉ S →
      ∃ a ∈ pairs H S, ∃ b ∈ pairs H S, a ≠ b ∧ f a = applyGate o v ∧ f b = applyGate o v

end Square

end QGCT.Gap.Tuple