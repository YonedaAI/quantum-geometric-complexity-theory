module

public import QGCT.Gap.LiftZero

/-!
# Gates for bounded existential and universal tests

A Boolean test is represented directly by its truth set. This avoids
paying twice for a witness comparison when only its value is needed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n c : ℕ} {ι : Type} [Fintype ι]

def feasible (P : BitString n → Prop) (c : ℕ) : Prop :=
  Synthesis interpretation (inputs n) {fun x => decide (P x)} c

theorem disj {P Q : BitString n → Prop} {d : ℕ} (hp : feasible P c) (hq : feasible Q d) :
    feasible (fun x => P x ∨ Q x) (c+d+1) := by
  refine (Synthesis.or hp hq).mono Set.Subset.rfl ?_ le_rfl
  apply Set.singleton_subset_iff.mpr
  apply Set.mem_singleton_iff.mpr
  exact funext fun x => Bool.eq_iff_iff.mpr (by simp)

theorem conj {P Q : BitString n → Prop} {d : ℕ} (hp : feasible P c) (hq : feasible Q d) :
    feasible (fun x => P x ∧ Q x) (c+d+1) := by
  refine (Synthesis.and hp hq).mono Set.Subset.rfl ?_ le_rfl
  apply Set.singleton_subset_iff.mpr
  apply Set.mem_singleton_iff.mpr
  exact funext fun x => Bool.eq_iff_iff.mpr (by simp)

theorem exists_gate (P : ι → BitString n → Prop) (hp : ∀ i, feasible (P i) c) :
    feasible (fun x => ∃ i, P i x) ((c+1)*Fintype.card ι+1) := by
  have h (s : Finset ι) : feasible (fun x => ∃ i ∈ s, P i x) ((c+1)*s.card+1) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa [feasible] using (Synthesis.const (s := inputs n) false)
    | @insert i s hi ih =>
      simpa only [exists_mem_insert,card_insert_of_notMem hi,Nat.mul_succ,
        add_assoc,add_left_comm,add_comm] using disj (hp i) ih
  simpa using h univ

theorem forall_gate (P : ι → BitString n → Prop) (hp : ∀ i, feasible (P i) c) :
    feasible (fun x => ∀ i, P i x) ((c+1)*Fintype.card ι+1) := by
  have h (s : Finset ι) : feasible (fun x => ∀ i ∈ s, P i x) ((c+1)*s.card+1) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa [feasible] using (Synthesis.const (s := inputs n) true)
    | @insert i s hi ih =>
      simpa only [forall_mem_insert,card_insert_of_notMem hi,Nat.mul_succ,
        add_assoc,add_left_comm,add_comm] using conj (hp i) ih
  simpa using h univ

def Simple (u : BitString n → BitString n) : Prop :=
  ∀ i, Synthesis interpretation (inputs n) {fun x => u x i} 1

theorem id_simple (n : ℕ) : Simple (id : BitString n → BitString n) := by
  intro i
  exact (Synthesis.of_mem (show (fun x => x i) ∈ inputs n from ⟨i,rfl⟩)).mono Set.Subset.rfl Set.Subset.rfl (by decide)

theorem mirror_simple (n : ℕ) : Simple (mirror (n := n)) := by
  intro i
  exact (Synthesis.of_mem (show (fun x => x i) ∈ inputs n from ⟨i,rfl⟩)).not

theorem Simple.upper {u : BitString n → BitString n} (hu : Simple u) (a : BitString n) :
    feasible (fun x => u x ≤ a) (3*n+1) := by
  have h (i : Fin n) : feasible (fun x => u x i ≤ a i) 2 := by
    cases he : a i
    · simpa [feasible,he,Bool.le_iff_imp] using (hu i).not
    simpa [feasible,he] using
      ((Synthesis.const (s := inputs n) true).mono Set.Subset.rfl Set.Subset.rfl
        (by decide : 1 ≤ 2))
  simpa only [Fintype.card_fin] using! forall_gate (fun i x => u x i ≤ a i) h

theorem Simple.lower {u : BitString n → BitString n} (hu : Simple u) (a : BitString n) :
    feasible (fun x => a ≤ u x) (3*n+1) := by
  have h (i : Fin n) : feasible (fun x => a i ≤ u x i) 2 := by
    cases he : a i
    · simpa [feasible,he] using
        ((Synthesis.const (s := inputs n) true).mono Set.Subset.rfl Set.Subset.rfl
          (by decide : 1 ≤ 2))
    simpa [feasible,he,Bool.le_iff_imp] using
      ((hu i).mono Set.Subset.rfl Set.Subset.rfl (by decide : 1 ≤ 2))
  simpa only [Fintype.card_fin] using! forall_gate (fun i x => a i ≤ u x i) h


end QGCT.Gap.Slices.Lift
