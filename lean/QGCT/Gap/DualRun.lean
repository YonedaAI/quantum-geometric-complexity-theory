module

public import QGCT.Gap.DualCharge

/-!
# Lifting every two-row move in both orientations

Every gate has one unit of cost available in each extension. A
non-negation uses just one unit in total. The remaining unit pays
for any gain in the number of pools breaking self-duality.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S T : Pool n} {f : BooleanFunction n}

def extended (a : Bool) (S : Pool n) := inputs (n+1) ∪ dualSystem a S

theorem extended_mono (a : Bool) (n : ℕ) : Monotone (extended (n := n) a) :=
  fun _ _ h => Set.union_subset_union Set.Subset.rfl (Set.image_mono h)

@[simp] theorem extended_empty (a : Bool) (n : ℕ) :
    extended a (∅ : Pool n) = inputs (n+1) := by simp [extended,dualSystem]

@[simp] theorem extended_insert (a : Bool) (S : Pool n) (f : BooleanFunction n) :
    extended a (insert f S) = insert (dualWire a f) (extended a S) := by
  rw [extended,dualSystem,Set.image_insert_eq,Set.union_insert]
  rfl

theorem extended_union (a : Bool) (S T : Pool n) :
    extended a (S ∪ T) = extended a S ∪ extended a T := by
  simp only [extended,dualSystem,Set.image_union]
  ext f
  simp only [Set.mem_union]
  tauto

theorem extended_seed (a : Bool) (n : ℕ) :
    Run (invariantRules (n+1) 2) {extended a (∅ : Pool n)} {extended a (inputs n)} 0 := by
  rw [extended_empty]
  exact visible_run _ (discard_run (Set.union_subset Set.Subset.rfl (dualSystem_inputs a n)))

theorem extended_exchange (a : Bool) (S T : Pool n) :
    Run (invariantRules (n+1) 2) ({extended a S}+{extended a T})
      ({extended a (S ∪ T)}+{extended a (S ∩ T)}) 0 := by
  rw [extended_union]
  have hu := visible_run 2 (exchange_run (extended a S) (extended a T))
  exact hu.trans ((visible_run 2 (discard_run (Set.subset_inter
    (extended_mono a n Set.inter_subset_left) (extended_mono a n Set.inter_subset_right)))).left _)

theorem extended_hidden (a : Bool) (h : f ∈ hull 2 S) :
    Run (invariantRules (n+1) 2) {extended a S} {extended a (insert f S)} 0 := by
  rw [extended_insert]
  exact hidden_run (hull_mono 2 Set.subset_union_right (dualSystem_hull a h))

theorem extended_control (a c : Bool) (S : Pool n) :
    Run (invariantRules (n+1) 2) {extended a S}
      {insert (dualWire a (fun _ => c)) (extended a S)} (sideCost a c) := by
  have hw : control n ∈ extended a S := Or.inl ⟨0,rfl⟩
  rw [dualWire_const,sideCost]
  split
  · rw [Set.insert_eq_of_mem hw]
    exact .refl _
  exact visible_run _ (gate_run _ .not (fun _ => control n) (fun _ => hw))

theorem extended_gate (a : Bool) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    Run (invariantRules (n+1) 2) {extended a S}
      {extended a (insert (applyGate o v) S)} (liftedCost a o) := by
  have hh (i) : dualWire a (v i) ∈ extended a S := Or.inr ⟨_,hv i,rfl⟩
  rw [extended_insert]
  cases o with
  | not =>
    change Run _ _ {insert (dualWire a (fun x => !(v 0 x))) _} 1
    rw [dualWire_neg]
    exact visible_run _ (gate_run _ .not (fun _ => dualWire a (v 0)) (fun _ => hh 0))
  | const c => exact extended_control a c S
  | and =>
    apply (extended_control a false S).trans (d := 0)
    apply hull_run
    apply Set.insert_subset _ ((Set.subset_insert _ _).trans (hull_extensive _ _))
    change dualWire a (fun x => v 0 x && v 1 x) ∈ _
    rw [dualWire_and]
    exact median_invisible (Set.mem_insert_of_mem _ (hh 0))
      (Set.mem_insert_of_mem _ (hh 1)) (Set.mem_insert _ _)
  | or =>
    apply (extended_control a true S).trans (d := 0)
    apply hull_run
    apply Set.insert_subset _ ((Set.subset_insert _ _).trans (hull_extensive _ _))
    change dualWire a (fun x => v 0 x || v 1 x) ∈ _
    rw [dualWire_or]
    exact median_invisible (Set.mem_insert_of_mem _ (hh 0))
      (Set.mem_insert_of_mem _ (hh 1)) (Set.mem_insert _ _)

def asymCount (A : Multiset (Pool n)) := (A.map asymmetry).sum

@[simp] theorem asymCount_single (S : Pool n) : asymCount {S} = asymmetry S := by
  simp [asymCount]

@[simp] theorem asymCount_add (A B : Multiset (Pool n)) :
    asymCount (A+B) = asymCount A + asymCount B := by simp [asymCount]

@[simp] theorem asymCount_nsmul (k : ℕ) (A : Multiset (Pool n)) :
    asymCount (k • A) = k*asymCount A := by
  simp [asymCount,Multiset.map_nsmul,Multiset.sum_nsmul]

theorem asymmetry_hidden (h : f ∈ hull 2 S) : asymmetry (insert f S) ≤ asymmetry S :=
  (asymmetry_mono n (Set.insert_subset h (hull_extensive _ _))).trans
    ((asymmetry_invariant n).hull_eq _).le

theorem liftedCost_sum (o : Op) : liftedCost false o + liftedCost true o = 1 + notCost o := by
  cases o with
  | const a => cases a <;> rfl
  | _ => rfl

theorem extended_move {m : Move (Pool n)} (hm : m ∈ invariantRules n 2) :
    ∃ c : Bool → ℕ,
      (∀ a, Run (invariantRules (n+1) 2) (m.take.map (extended a)) (m.give.map (extended a)) (c a)) ∧
      (∀ a, c a ≤ m.cost) ∧
      c false + c true + asymCount m.give ≤ 2*m.cost + asymCount m.take := by
  rcases (mem_profileRules _).mp hm with ⟨e,he,rfl⟩ | ⟨U,g,hg,rfl⟩
  · rcases (mem_rules _).mp he with rfl | ⟨U,V,ht,rfl⟩ | ⟨U,V,rfl⟩ | ⟨U,o,v,hv,rfl⟩
    · refine ⟨fun _ => 0,fun a => ?_,fun _ => Nat.zero_le _,?_⟩
      · simpa only [scaleMove,seed,Multiset.map_singleton] using extended_seed a n
      simp [scaleMove,seed,asymmetry,dual_inputs]
    · refine ⟨fun _ => 0,fun a => ?_,fun _ => Nat.zero_le _,?_⟩
      · simpa only [scaleMove,Batch.discard,Multiset.map_singleton] using
          visible_run 2 (discard_run (extended_mono a n ht))
      simpa [scaleMove,Batch.discard] using asymmetry_mono n ht
    · refine ⟨fun _ => 0,fun a => ?_,fun _ => Nat.zero_le _,?_⟩
      · simpa only [scaleMove,exchange,Multiset.map_add,Multiset.map_singleton] using
          extended_exchange a U V
      simpa only [scaleMove,exchange,asymCount_add,asymCount_single,mul_zero,zero_add] using
        asymmetry_square U V
    refine ⟨fun a => liftedCost a o,fun a => ?_,fun a => liftedCost_le a o,?_⟩
    · simpa only [scaleMove,gate,Multiset.map_singleton] using extended_gate a U o v hv
    simp only [scaleMove,gate,asymCount_single,liftedCost_sum]
    have := asymmetry_step U o v hv
    omega
  refine ⟨fun _ => 0,fun a => ?_,fun _ => Nat.zero_le _,?_⟩
  · simpa only [hiddenMove,Multiset.map_singleton] using extended_hidden a hg
  simpa [hiddenMove] using asymmetry_hidden hg

end QGCT.Gap.Slices
