module

public import QGCT.Quantum.PanelSynthLabel

/-!
# A linear-size shared implementation

The two orientations reuse all degree comparisons and reciprocal
edge tests. Every ordered address query scans all matrix entries,
combining a column condition first and then a row condition.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

private lemma some_cost {n : ℕ} {s : Set (BooleanFunction n)} {a : ℕ} {ι : Type} [Fintype ι]
    (I : Finset ι) (g : ι → BooleanFunction n)
    (h : ∀ i, Synthesis interpretation s {g i} a) (f : BooleanFunction n)
    (he : ∀ x, f x = true ↔ ∃ i ∈ I, g i x = true) :
    Synthesis interpretation s {f} (Fintype.card ι*(a+1)+1) := by
  apply (Synthesis.exists_mem I g (fun _ => a) (fun i _ => h i)).mono Set.Subset.rfl
  · rw [Set.singleton_subset_iff,Set.mem_singleton_iff]
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [he]
    simp
  rw [sum_const,smul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_univ I)) _

def row (b : Bool) (q : Fin 6) (v : Fin m) : BooleanFunction (m*m) :=
  fun x => decide (∃ u ∈ univ.erase v, (label q u (view b x) &&
    view b x (edge v u)) = true)

lemma row_cost (b : Bool) (q : Fin 6) (v : Fin m) :
    Synthesis interpretation (stage m b) {row b q v} (2*m+1) := by
  have h (u) : Synthesis interpretation (stage m b)
      {fun x => label q u (view b x) && view b x (edge v u)} 1 :=
    (label_cost b q u).and (Synthesis.of_mem (Or.inl (Or.inl (view_edge b v u))))
  apply (some_cost (univ.erase v) _ h (row b q v) (by intro; simp [row])).mono
    Set.Subset.rfl Set.Subset.rfl
  rw [Fintype.card_fin]
  omega

lemma read_cost (m : ℕ) (b : Bool) (p q : Fin 6) :
    Synthesis interpretation (stage m b)
      {fun x => readArc p q (view b x)} (2*(m*m)+3*m+1) := by
  have h (v : Fin m) := (label_cost b p v).and (row_cost b q v)
  refine (some_cost univ _ h _ ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
  · intro x
    simp [row,and_assoc]
  rw [Fintype.card_fin]
  exact le_of_eq (by ring)

lemma test_cost (m : ℕ) (b : Bool) :
    Synthesis interpretation (source m) {fun x => test m (view b x)} (18*(m*m)+23*m+7) := by
  have hg := (read_cost m b 0 1).and (read_cost m b 4 5)
  have ht := (positive_cost m b).and (hg.or (read_cost m b 2 3))
  apply ((stage_cost m b).trans ht).mono Set.Subset.rfl Set.Subset.rfl
  omega

theorem accept_cost (hm : 65536 ≤ m) :
    Synthesis interpretation (inputs (m*m)) {accept m} (65*(m*m)+46*m+15) := by
  have hb := (counts_cost hm).union (mutuals_cost m)
  have hr := (test_cost m false).or (test_cost m true)
  apply (hb.trans hr).mono Set.Subset.rfl Set.Subset.rfl
  omega

theorem small (hm : 65536 ≤ m) :
    ∃ C : Circuit signature (m*m) 1, C.Computes interpretation (single (accept m)) ∧
      C.size ≤ 66*(m*m) := by
  obtain ⟨C,hc,hs⟩ := (accept_cost hm).exists_circuit
  have := Nat.mul_le_mul_right m hm
  exact ⟨C,hc,by omega⟩

end QGCT.Quantum.Panel
