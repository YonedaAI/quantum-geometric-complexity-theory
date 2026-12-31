module

public import QGCT.Gap.ProfileDensity

/-!
# A single profile batch equals ordinary profile complexity

When invisible insertions are free, a one-pool execution computes
exactly a profile trace. The only multi-pool option is exchange,
which cannot occur in a single pool.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d g r : ℕ} {S T U : Pool n} {f : BooleanFunction n}

abbrev invariantRules (n d : ℕ) := profileRules n d 1 0

def invariantCost (d : ℕ) (S : Pool n) (N : ℕ) := Batch.cost (invariantRules n d) ∅ S N

theorem Mixed.erase {A B : Multiset (Pool n)} (h : Mixed d A B g r) : Run (invariantRules n d) A B g := by
  simpa only [one_mul,zero_mul,add_zero] using h.weighted 1 0

theorem visible_run (d : ℕ) {A B : Multiset (Pool n)} (h : Run (rules n) A B g) :
    Run (invariantRules n d) A B g := (mixed_of_run _ h).erase

theorem hidden_run (hf : f ∈ hull d S) :
    Run (invariantRules n d) {S} {insert f S} 0 :=
  Run.single (hiddenMove 0 S f) ((mem_profileRules _).mpr (Or.inr ⟨S,f,hf,rfl⟩))

theorem hidden_union (hs : T ⊆ hull d S) : Run (invariantRules n d) {S} {T ∪ S} 0 := by
  have hu (A : Finset (BooleanFunction n)) (ha : (A : Pool n) ⊆ hull d S) :
      Run (invariantRules n d) {S} {(A : Pool n) ∪ S} 0 := by
    induction A using Finset.induction_on with
    | empty => simp only [coe_empty,Set.empty_union]; exact .refl _
    | @insert f A _ ih =>
      rw [coe_insert,Set.insert_union]
      have hr := ih fun _ h => ha (mem_insert_of_mem h)
      exact hr.trans (hidden_run (hull_mono d Set.subset_union_right (ha (mem_insert_self _ _))))
  simpa only [Set.coe_toFinset] using hu T.toFinset (by simpa using hs)

theorem hull_run (hs : T ⊆ hull d S) : Run (invariantRules n d) {S} {T} 0 :=
  (hidden_union hs).trans (visible_run _ (discard_run Set.subset_union_left))

theorem Trace.run (h : Trace d S g) : Run (invariantRules n d) {∅} {S} g := by
  induction h with
  | start => exact visible_run _ (seed_run _)
  | @gate U s _ o v hv ih =>
    have hs : Set.range v ⊆ hull d U := by rintro _ ⟨i,rfl⟩; exact hv i
    have hu := ih.trans (hidden_union hs)
    have he := visible_run d (gate_run (Set.range v ∪ U) o v (fun i => Or.inl ⟨i,rfl⟩))
    exact (hu.trans he).trans (visible_run _ (discard_run
      (Set.insert_subset_insert Set.subset_union_right)))

theorem invariant_one_sound (p : Price n) (hp : ProfileInvariant d p.value)
    {A B : Multiset (Pool n)} (h : Run (invariantRules n d) A B g) (ha : A.card = 1) :
    (B.map p.value).sum ≤ (A.map p.value).sum + g := by
  induction h with
  | refl => simp
  | cons m hm Z _ ih =>
    have hz : (m.give + Z).card = 1 := by
      rw [Multiset.card_add,profile_conservative n d 1 0 _ hm,← Multiset.card_add]
      exact ha
    specialize ih hz
    have hh : (m.give.map p.value).sum ≤ (m.take.map p.value).sum + m.cost := by
      rcases (mem_profileRules _).mp hm with ⟨e,he,rfl⟩ | ⟨S,f,hf,rfl⟩
      · have hc : e.take.card = 1 := by
          have hl : e.take.card ≤ 1 := (Nat.le_add_right _ Z.card).trans
            (by rw [← Multiset.card_add]; exact ha.le)
          rcases (mem_rules _).mp he with rfl | ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
          all_goals simp [seed,Batch.discard,exchange,gate] at hl ⊢
        simpa only [scaleMove,one_mul] using one_pool_sound p (Run.single e he) hc
      have hu := p.mono (Set.insert_subset hf (hull_extensive d S))
      rw [hp.hull_eq] at hu
      simpa [hiddenMove] using hu
    simp only [Multiset.map_add,Multiset.sum_add] at ih ⊢
    omega

theorem invariant_one (d : ℕ) (S : Pool n) : invariantCost d S 1 = profileCost d S := by
  apply le_antisymm
  · obtain ⟨U,h,hs⟩ := profileCost_spec d S
    apply cost_le
    simp only [one_nsmul]
    exact h.run.trans (hull_run hs)
  have hh : Run (invariantRules n d) {∅} {S} (invariantCost d S 1) := by
    simpa only [one_nsmul] using! cost_spec (profile_access n d 1 0) S 1
  have hu := invariant_one_sound (profilePrice n d) (profileCost_invariant n d) hh
    (Multiset.card_singleton _)
  have he : (profilePrice n d).value ∅ = 0 := Nat.eq_zero_of_le_zero
    (((profilePrice n d).mono (Set.empty_subset _)).trans (profilePrice n d).free.le)
  change (profilePrice n d).value S ≤ _
  simpa only [Multiset.map_singleton,Multiset.sum_singleton,he,zero_add] using hu

end QGCT.Gap.Slices
