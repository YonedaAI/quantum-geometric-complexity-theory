module

public import QGCT.Gap.SignedWire
public import QGCT.Gap.ProfileSingle

/-!
# Translating arbitrary inversion batches into two-row executions

The encoding retains the extra input projections in each working
pool. This keeps both tag wires available through every exchange.
The number of paid gates is unchanged.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n c N : ℕ} {S T : Pool n} {A B : Multiset (Pool n)}

def signedWork (S : Pool n) := inputs (n+2) ∪ signedPool S

theorem signedWork_mono (n : ℕ) : Monotone (signedWork (n := n)) :=
  fun _ _ h => Set.union_subset_union Set.Subset.rfl (Set.image_mono h)

@[simp] theorem signedWork_empty (n : ℕ) : signedWork (∅ : Pool n) = inputs (n+2) := by
  simp [signedWork,signedPool]

@[simp] theorem signedWork_insert (S : Pool n) (f : BooleanFunction n) :
    signedWork (insert f S) = insert (signedWire f) (signedWork S) := by
  rw [signedWork,signedPool,Set.image_insert_eq,Set.union_insert]
  rfl

theorem signedWork_union (S T : Pool n) : signedWork (S ∪ T) = signedWork S ∪ signedWork T := by
  simp only [signedWork,signedPool,Set.image_union]
  ext f
  simp only [Set.mem_union]
  tauto

theorem signedWork_initial (n : ℕ) :
    Run (invariantRules (n+2) 2) {signedWork (∅ : Pool n)} {signedWork (inputs n)} 0 := by
  rw [signedWork_empty]
  exact hull_run (Set.union_subset (hull_extensive _ _) (signed_inputs n))

theorem signedWork_gate (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) :
    Run (invariantRules (n+2) 2) {signedWork S} {signedWork (insert (applyGate o v) S)} (notCost o) := by
  have ht : leftTag n ∈ signedWork S := Or.inl (leftTag_mem _)
  have hu : rightTag n ∈ signedWork S := Or.inl (rightTag_mem _)
  have he (i) : signedWire (v i) ∈ signedWork S := Or.inr ⟨v i,hv i,rfl⟩
  rw [signedWork_insert]
  cases o with
  | const a =>
    apply hidden_run
    apply hull_extensive
    change signedWire (fun _ : BitString n => a) ∈ signedWork S
    rw [signed_const]
    split <;> assumption
  | and =>
    apply hidden_run
    change signedWire (fun x => v 0 x && v 1 x) ∈ _
    rw [signed_and]
    exact median_invisible (he 0) (he 1) ht
  | or =>
    apply hidden_run
    change signedWire (fun x => v 0 x || v 1 x) ∈ _
    rw [signed_or]
    exact median_invisible (he 0) (he 1) hu
  | not =>
    let a := fun _ : Fin 1 => signedWire (v 0)
    let f := fun x => !(signedWire (v 0) x)
    have hw : Run (invariantRules (n+2) 2) {signedWork S} {insert f (signedWork S)} 1 :=
      visible_run _ (gate_run _ .not a (fun _ => he 0))
    apply hw.trans (d := 0)
    apply hull_run
    apply Set.insert_subset _ ((Set.subset_insert _ _).trans (hull_extensive _ _))
    change signedWire (fun x => !(v 0 x)) ∈ _
    rw [signed_not]
    exact median_invisible (Set.mem_insert_of_mem _ ht) (Set.mem_insert_of_mem _ hu)
      (Set.mem_insert _ _)

theorem signedWork_exchange (S T : Pool n) :
    Run (invariantRules (n+2) 2) ({signedWork S}+{signedWork T})
      ({signedWork (S ∪ T)}+{signedWork (S ∩ T)}) 0 := by
  rw [signedWork_union]
  have hs := visible_run 2 (exchange_run (signedWork S) (signedWork T))
  exact hs.trans ((visible_run 2 (discard_run (Set.subset_inter
    (signedWork_mono n Set.inter_subset_left) (signedWork_mono n Set.inter_subset_right)))).left _)

theorem signedWork_move {m : Move (Pool n)} (hm : m ∈ inversionRules n) :
    Run (invariantRules (n+2) 2) (m.take.map signedWork) (m.give.map signedWork) m.cost := by
  rcases (mem_weightedRules notCost _).mp hm with rfl | ⟨S,T,ht,rfl⟩ |
    ⟨S,T,rfl⟩ | ⟨S,o,v,hv,rfl⟩
  · simpa only [seed,Multiset.map_singleton] using signedWork_initial n
  · simpa only [Batch.discard,Multiset.map_singleton] using
      visible_run 2 (discard_run (signedWork_mono n ht))
  · simpa only [exchange,Multiset.map_add,Multiset.map_singleton] using signedWork_exchange S T
  simpa only [weightedGate,Multiset.map_singleton] using signedWork_gate S o v hv

theorem signedWork_run (h : Run (inversionRules n) A B c) :
    Run (invariantRules (n+2) 2) (A.map signedWork) (B.map signedWork) c := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih =>
    rw [Multiset.map_add]
    rw [Multiset.map_add] at ih
    exact ((signedWork_move hm).right _).trans ih

theorem signed_run (h : Run (inversionRules n) (A+N • {∅}) (A+N • {S}) c) :
    Run (invariantRules (n+2) 2) (A.map signedWork+N • {∅}) (A.map signedWork+N • {signedPool S}) c := by
  have hu := signedWork_run h
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,signedWork_empty] at hu
  have hs := ((visible_run 2 (seed_run (n+2))).smul N).left (A.map signedWork)
  have ht := ((visible_run 2 (discard_run
    (show signedPool S ⊆ signedWork S from Set.subset_union_right))).smul N).left (A.map signedWork)
  simpa only [mul_zero,zero_add,add_zero] using (hs.trans hu).trans ht

theorem signed_cost_le (S : Pool n) (N : ℕ) :
    invariantCost 2 (signedPool S) N ≤ inversionCost S N := by
  have hr := signed_run ((cost_spec (weighted_access notCost n) S N).left 0)
  simp only [Multiset.map_zero,zero_add] at hr
  exact cost_le hr

end QGCT.Gap.Slices
