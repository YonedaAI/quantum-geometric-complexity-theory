module

public import QGCT.Quantum.ScatterIntersection

/-!
# Cost of the entire collection of disjointness tests

All tests reuse the same degree comparisons. Each of the 320
permutations per orientation costs at most two gates per matrix entry,
plus the control checks and a constant term.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

open QGCT.Quantum.Panel

variable {x y : BitString (m*m)} {k l : Fin 16}

namespace Blocks

variable (B : Blocks m)

lemma sample_cost (b : Bool) (i : Fin 20) (k : Fin 16) :
    Synthesis interpretation (source m)
      {fun x => B.sample i k (view b x)} (2*(m*m)+1) := by
  have hv (a : B.Point i) :
      Synthesis interpretation (source m) {fun x => view b x a.val} 0 := by
    obtain ⟨⟨v,u⟩,he⟩ := finProdFinEquiv.surjective a.val
    rw [← he]
    exact Synthesis.of_mem (Or.inl (view_edge b v u))
  have ht (a : B.Point i) := (hv a).and (hv (B.perms i k a))
  unfold sample
  refine (Synthesis.exists_mem univ
    (fun a x => view b x a.val && view b x (B.perms i k a).val)
    (fun _ => 1) (fun a _ => ht a)).mono Set.Subset.rfl ?_ ?_
  · exact Set.Subset.rfl
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe]
  have := (card_le_univ (B.data i)).trans (Fintype.card_fin _).le
  omega

lemma mode_cost (b : Bool) (i : Fin 20) (k : Fin 16) :
    Synthesis interpretation (source m)
      {fun x => B.mode i k (view b x)} (2*(m*m)+3) := by
  have hv (v : Fin m) : Synthesis interpretation (source m)
      {fun x => reaches false (some 5) v (view b x)} 0 :=
    Synthesis.of_mem (Or.inr (Or.inl (view_count _ _ _ _)))
  apply (((hv (B.anchor i)).and (hv (B.select i k))).and
    (B.sample_cost b i k)).mono Set.Subset.rfl Set.Subset.rfl
  omega

lemma scan_cost (b : Bool) : Synthesis interpretation (source m)
    {fun x => B.scan (view b x)} (640*(m*m)+1281) := by
  unfold scan
  refine (Synthesis.exists_mem univ
    (fun (p : Fin 20 × Fin 16) x => B.mode p.1 p.2 (view b x))
    (fun _ => 2*(m*m)+3) (fun p _ => B.mode_cost b p.1 p.2)).mono Set.Subset.rfl ?_ ?_
  · exact Set.Subset.rfl
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

theorem predicate_cost (hm : 65536 ≤ m) :
    Synthesis interpretation (inputs (m*m)) {B.predicate} (1358*(m*m)) := by
  have hb := (counts_cost hm).union (mutuals_cost m)
  have ha := (test_cost m false).or (test_cost m true)
  have hp := (stage_cost m false).trans (positive_cost m false)
  have hs := (B.scan_cost false).or (B.scan_cost true)
  apply (hb.trans (ha.or (hp.and hs))).mono Set.Subset.rfl Set.Subset.rfl
  linarith only [hm,Nat.mul_le_mul_right m hm]

theorem circuit (hm : 65536 ≤ m) :
    ∃ C : Circuit signature (m*m) 1, C.Computes interpretation (single B.predicate) ∧
      C.size ≤ 1358*(m*m) := (B.predicate_cost hm).exists_circuit

end Blocks

end QGCT.Quantum.Scatter
