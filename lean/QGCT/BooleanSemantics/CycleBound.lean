module

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Boolean.Synthesis
import Mathlib.Tactic.Ring

/-!
# A cubic Boolean gate bound for exact single-cycle recognition

A Boolean matrix is a permutation matrix if each row has exactly one true
entry and each column is hit. On such matrices it remains to check that one
vertex reaches all the others. The synthesis proof shares the entire vector
of reachability bits at every step. Sizes count De Morgan gates including
constants, as in CSLib.
-/

@[expose] public section

namespace QGCT.BooleanSemantics

open Finset Equiv Cslib Cslib.Circuits
open Cslib.Circuits.Boolean (signature interpretation synthesis_minterm)
open Cslib.Circuits.IncidenceCNF (cycleFn)
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)

namespace ExactCycle

variable {m : ℕ}

/-- The bit dispatched to entry `(i,j)` of a row-major input matrix. -/
def arc (i j : Fin m) : BooleanFunction (m * m) := fun x => x (finProdFinEquiv (i, j))

/-- A specified row contains exactly one one. -/
def rowOne (i : Fin m) : BooleanFunction (m * m) :=
  fun x => decide (∃ j : Fin m, (fun k => arc i k x) = (fun k => decide (j = k)))

/-- A specified column is nonempty. -/
def colHit (j : Fin m) : BooleanFunction (m * m) :=
  fun x => decide (∃ i : Fin m, arc i j x = true)

def permutationTest (m : ℕ) : BooleanFunction (m * m) :=
  fun x => decide (∀ i : Fin m, rowOne i x = true) && decide (∀ j : Fin m, colHit j x = true)

theorem permutationTest_iff (x : BitString (m * m)) :
    permutationTest m x = true ↔ ∃ σ : Perm (Fin m), matrixBits σ = x := by
  simp only [permutationTest, rowOne, colHit, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hrow, hcol⟩
    choose f hf using hrow
    have hsurj : Function.Surjective f := by
      intro j
      obtain ⟨i, hi⟩ := hcol j
      refine ⟨i, of_decide_eq_true ?_⟩
      exact (congrFun (hf i) j).symm.trans hi
    let σ : Perm (Fin m) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
    refine ⟨σ, ?_⟩
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [matrixBits_finProdFinEquiv]
    exact (congrFun (hf i) j).symm
  · rintro ⟨σ, rfl⟩
    exact ⟨fun i => ⟨σ i, funext fun j => matrixBits_finProdFinEquiv σ i j⟩,
      fun j => ⟨σ.symm j, by simp [arc]⟩⟩

theorem synthesis_rowOne (i : Fin m) :
    Synthesis interpretation (inputs (m * m)) {rowOne i} (m * (2 * m + 2) + 1) := by
  have h := Synthesis.exists_mem univ
    (fun j : Fin m => fun x : BitString (m * m) =>
      decide ((fun k => arc i k x) = (fun k => decide (j = k))))
    (fun _ => 2 * m + 1)
    (fun j _ => synthesis_minterm (fun k => finProdFinEquiv (i, k)) (fun k => decide (j = k)))
  simpa [rowOne, Nat.add_assoc] using! h

theorem synthesis_colHit (j : Fin m) :
    Synthesis interpretation (inputs (m * m)) {colHit j} (m + 1) := by
  have h := Synthesis.exists_mem (s := inputs (m * m)) univ
    (fun i : Fin m => arc i j) (fun _ => 0)
    (fun i _ => Synthesis.of_mem ⟨finProdFinEquiv (i, j), rfl⟩)
  simpa [colHit] using! h

theorem synthesis_permutationTest (m : ℕ) :
    Synthesis interpretation (inputs (m * m)) {permutationTest m}
      (2 * m ^ 3 + 3 * m ^ 2 + 4 * m + 3) := by
  have hr := Synthesis.forall_mem univ (rowOne (m := m)) (fun _ => m * (2 * m + 2) + 1)
    (fun i _ => synthesis_rowOne i)
  have hc := Synthesis.forall_mem univ (colHit (m := m)) (fun _ => m + 1)
    (fun j _ => synthesis_colHit j)
  have h := hr.and hc
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mem_univ, true_implies] at h
  exact h.mono Set.Subset.rfl Set.Subset.rfl (le_of_eq (by ring))

/-- Reachability in at most `t` arcs from a specified root. -/
def reach (r : Fin m) : ℕ → Fin m → BooleanFunction (m * m)
  | 0, j => fun _ => decide (r = j)
  | t + 1, j => fun x => reach r t j x ||
      decide (∃ i : Fin m, (reach r t i x && arc i j x) = true)

theorem reach_matrixBits (r : Fin m) (σ : Perm (Fin m)) (t : ℕ) (j : Fin m) :
    reach r t j (matrixBits σ) = true ↔ ∃ a ≤ t, (σ ^ a) r = j := by
  induction t generalizing j with
  | zero => simp [reach]
  | succ t ih =>
    simp only [reach, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, ih,
      arc, matrixBits_finProdFinEquiv]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨i, ⟨a, ha, h⟩, hi⟩)
      · exact ⟨a, Nat.le_succ_of_le ha, h⟩
      · exact ⟨a + 1, Nat.succ_le_succ ha, by rw [pow_succ', Perm.mul_apply, h, hi]⟩
    · rintro ⟨a, ha, rfl⟩
      cases a with
      | zero => exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
      | succ a =>
        exact Or.inr ⟨(σ ^ a) r, ⟨a, Nat.le_of_succ_le_succ ha, rfl⟩,
          by rw [pow_succ', Perm.mul_apply]⟩

theorem synthesis_reach (r : Fin m) (t : ℕ) :
    Synthesis interpretation (inputs (m * m)) (Set.range (reach r t))
      (m + t * (m * (2 * m + 2))) := by
  induction t with
  | zero =>
    have h := Synthesis.family (I := interpretation) (s := inputs (m * m))
      (reach r 0) (fun _ => 1) (fun j => Synthesis.const (decide (r = j)))
    simpa using h
  | succ t ih =>
    let s := inputs (m * m) ∪ Set.range (reach r t)
    have hold (i : Fin m) : Synthesis interpretation s {reach r t i} 0 :=
      Synthesis.of_mem (Set.mem_union_right _ ⟨i, rfl⟩)
    have hedge (i j : Fin m) : Synthesis interpretation s {arc i j} 0 :=
      Synthesis.of_mem (Set.mem_union_left _ ⟨finProdFinEquiv (i, j), rfl⟩)
    have hnext (j : Fin m) : Synthesis interpretation s {reach r (t + 1) j} (2 * m + 2) := by
      have h := Synthesis.exists_mem univ
        (fun i x => reach r t i x && arc i j x) (fun _ => 1)
        (fun i _ => (hold i).and (hedge i j))
      simpa [reach, Nat.mul_comm] using (hold j).or h
    have h := ih.trans (Synthesis.family (reach r (t + 1)) (fun _ => 2 * m + 2) hnext)
    simpa [Nat.succ_mul, Nat.add_assoc] using h

def connected (r : Fin m) : BooleanFunction (m * m) :=
  fun x => decide (∀ j : Fin m, reach r m j x = true)

theorem connected_iff (r : Fin m) (σ : Perm (Fin m)) :
    connected r (matrixBits σ) = true ↔ σ.IsCycleOn Set.univ := by
  simp only [connected, decide_eq_true_eq, reach_matrixBits]
  constructor
  · intro h
    have hs (j) : σ.SameCycle r j := by
      obtain ⟨a, _, ha⟩ := h j
      exact ⟨a, by simpa using ha⟩
    exact ⟨Set.bijOn_univ.mpr σ.bijective, fun i _ j _ => (hs i).symm.trans (hs j)⟩
  · intro h j
    have h' : σ.IsCycleOn (univ : Finset (Fin m)) := by simpa using h
    obtain ⟨a, ha, he⟩ := h'.exists_pow_eq (mem_univ r) (mem_univ j)
    rw [card_univ, Fintype.card_fin] at ha
    exact ⟨a, ha.le, he⟩

theorem synthesis_connected (r : Fin m) :
    Synthesis interpretation (inputs (m * m)) {connected r} (2 * m ^ 3 + 2 * m ^ 2 + 2 * m + 1) := by
  have h := (synthesis_reach r m).trans (Synthesis.forall_mem univ (reach r m) (fun _ => 0)
    (fun j _ => Synthesis.of_mem (Set.mem_union_right _ ⟨j, rfl⟩)))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mem_univ, true_implies] at h
  exact h.mono Set.Subset.rfl Set.Subset.rfl (le_of_eq (by ring))

theorem cycleFn_eq (r : Fin m) :
    cycleFn m = fun x => permutationTest m x && connected r x := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [cycleFn, decide_eq_true_eq, Bool.and_eq_true, permutationTest_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, rfl⟩, (connected_iff r σ).mpr hσ⟩
  · rintro ⟨⟨σ, rfl⟩, hc⟩
    exact ⟨σ, (connected_iff r σ).mp hc, rfl⟩

end ExactCycle

/-- An explicit cubic upper bound on the minimum number of shared Boolean
gates for CSLib's exact-cycle predicate. This is an unrestricted Boolean DAG. -/
theorem cycleFn_complexity_le (m : ℕ) :
    complexity interpretation (single (cycleFn m)) ≤ 4 * m ^ 3 + 5 * m ^ 2 + 6 * m + 5 := by
  suffices Synthesis interpretation (inputs (m * m)) {cycleFn m}
      (4 * m ^ 3 + 5 * m ^ 2 + 6 * m + 5) by
    obtain ⟨c, hc, hs⟩ := this.exists_circuit
    exact (complexity_le_of_computes c hc).trans hs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : cycleFn 0 = fun _ => true := by
      funext x
      simp only [cycleFn, decide_eq_true_eq]
      exact ⟨1, Perm.isCycleOn_of_subsingleton _ _, funext (fun i => Fin.elim0 i)⟩
    rw [h]
    exact (Synthesis.const true).mono Set.Subset.rfl Set.Subset.rfl (by decide)
  · let r : Fin m := ⟨0, hm⟩
    rw [ExactCycle.cycleFn_eq r]
    exact ((ExactCycle.synthesis_permutationTest m).and (ExactCycle.synthesis_connected r)).mono
      Set.Subset.rfl Set.Subset.rfl (le_of_eq (by ring))

end QGCT.BooleanSemantics
