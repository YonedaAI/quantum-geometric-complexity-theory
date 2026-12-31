module

public import QGCT.Gap.SignedRun

/-!
# Restricting a two-row execution to the 01 face

Every invisible insertion restricts to an invisible insertion and
therefore has zero relative inversion complexity. Every visible gate
costs at most one negation after restriction. This proves equality of
all batch costs, including those with no reserve.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n c N : ℕ} {U V : Pool (n+2)} {f : BooleanFunction (n+2)}
  {A B : Multiset (Pool (n+2))}

@[simp] theorem read_empty (n : ℕ) : readPool (∅ : Pool (n+2)) = ∅ := by simp [readPool]

@[simp] theorem read_insert (U : Pool (n+2)) (f : BooleanFunction (n+2)) :
    readPool (insert f U) = insert (readWire f) (readPool U) := Set.image_insert_eq

theorem read_mono (n : ℕ) : Monotone (readPool (n := n)) :=
  fun _ _ h => Set.image_mono h

theorem read_hull {d : ℕ} (h : f ∈ hull d U) : readWire f ∈ hull d (readPool U) := by
  intro x
  obtain ⟨g,hg,he⟩ := mem_hull.mp h (face ∘ x)
  exact ⟨_,⟨g,hg,rfl⟩,he⟩

theorem read_hidden (h : f ∈ hull 2 U) :
    Run (inversionRules n) {readPool U} {readPool (insert f U)} 0 := by
  apply monotone_run
  intro x y hxy
  apply hxy.hull.restrict
  rw [read_insert]
  exact Set.insert_subset (read_hull h) (hull_extensive _ _)

theorem read_initial (n : ℕ) :
    Run (inversionRules n) {∅} {readPool (inputs (n+2))} 0 := by
  apply (weighted_seed_run notCost n).trans (d := 0)
  apply monotone_run
  intro x y h f hf
  have hm : Monotone f := read_inputs n hf
  exact Bool.le_iff_imp.mp (hm (h.le Set.Subset.rfl))

theorem read_exchange (U V : Pool (n+2)) :
    Run (inversionRules n) ({readPool U}+{readPool V}) ({readPool (U ∪ V)}+{readPool (U ∩ V)}) 0 := by
  rw [show readPool (U ∪ V) = readPool U ∪ readPool V from Set.image_union _ _ _]
  have hh := weighted_exchange_run notCost (readPool U) (readPool V)
  exact hh.trans ((weighted_discard_run notCost (Set.subset_inter
    (read_mono n Set.inter_subset_left) (read_mono n Set.inter_subset_right))).left _)

theorem read_gate (U : Pool (n+2)) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction (n+2))
    (hv : ∀ i, v i ∈ U) :
    Run (inversionRules n) {readPool U} {readPool (insert (applyGate o v) U)} (notCost o) := by
  rw [read_insert]
  exact weighted_gate_run notCost (readPool U) o (readWire ∘ v) (fun i => ⟨v i,hv i,rfl⟩)

theorem read_move {m : Move (Pool (n+2))} (hm : m ∈ invariantRules (n+2) 2) :
    ∃ c ≤ m.cost, Run (inversionRules n) (m.take.map readPool) (m.give.map readPool) c := by
  rcases (mem_profileRules _).mp hm with ⟨e,he,rfl⟩ | ⟨U,f,hf,rfl⟩
  · rcases (mem_rules _).mp he with rfl | ⟨U,V,hs,rfl⟩ | ⟨U,V,rfl⟩ | ⟨U,o,v,hv,rfl⟩
    · refine ⟨0,Nat.zero_le _,?_⟩
      simpa only [scaleMove,seed,Multiset.map_singleton,read_empty] using read_initial n
    · refine ⟨0,Nat.zero_le _,?_⟩
      simpa only [scaleMove,Batch.discard,Multiset.map_singleton] using
        weighted_discard_run notCost (read_mono n hs)
    · refine ⟨0,Nat.zero_le _,?_⟩
      simpa only [scaleMove,exchange,Multiset.map_add,Multiset.map_singleton] using read_exchange U V
    refine ⟨notCost o,show notCost o ≤ 1 by cases o <;> simp,?_⟩
    simpa only [scaleMove,gate,Multiset.map_singleton] using read_gate U o v hv
  refine ⟨0,Nat.zero_le _,?_⟩
  simpa only [hiddenMove,Multiset.map_singleton] using read_hidden hf

theorem read_run (h : Run (invariantRules (n+2) 2) A B c) :
    ∃ e ≤ c, Run (inversionRules n) (A.map readPool) (B.map readPool) e := by
  induction h with
  | refl => exact ⟨0,le_rfl,.refl _⟩
  | cons m hm Z _ ih =>
    obtain ⟨e,he,h₁⟩ := read_move hm
    obtain ⟨j,hj,h₂⟩ := ih
    rw [Multiset.map_add] at h₂ ⊢
    exact ⟨e+j,Nat.add_le_add he hj,(h₁.right _).trans h₂⟩

theorem signed_cost (S : Pool n) (N : ℕ) :
    invariantCost 2 (signedPool S) N = inversionCost S N := by
  apply le_antisymm (signed_cost_le S N)
  obtain ⟨e,he,hr⟩ := read_run (cost_spec (profile_access (n+2) 2 1 0) (signedPool S) N)
  simp only [Multiset.map_nsmul,Multiset.map_singleton,read_empty,read_signedPool] at hr
  exact (cost_le hr).trans he

theorem signed_rate (S : Pool n) :
    invariantRate 2 (signedPool S) = rate (inversionRules n) ∅ S := by
  rw [invariantRate,profileRate,Nat.cast_one,div_one,rate,rate]
  apply iInf_congr
  intro N
  change (invariantCost 2 (signedPool S) (N+1) : ℝ) / _ =
    (inversionCost S (N+1) : ℝ) / _
  rw [signed_cost]

theorem signed_markov {m : ℕ} (F : BitString n → BitString m) :
    profileCost 2 (signedPool (Voting.coordinates F)) = Nat.clog 2 (decrease F+1) := by
  rw [← invariant_one,signed_cost]
  apply eq_of_forall_ge_iff
  intro k
  rw [← one_mul k,inversionCost,inversion_batch_iff F (by decide : 0 < 1),one_mul]

end QGCT.Gap.Slices
