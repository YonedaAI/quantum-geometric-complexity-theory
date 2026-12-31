module

public import QGCT.Quantum.SurplusCluster

/-!
# A restriction bound for every collection of disjoint savings
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

open Equiv QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Shield

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))}

lemma cluster (A : Finset (Gain C (arcInputs m))) (hm : 201*(k+7) ≤ m) :
    ∃ B ⊆ A, A.card ≤ 17*B.card ∧ 2*(vertices (used B)).card+k ≤ m := by
  let t := (m-k)/2
  have hv (p : Gain C (arcInputs m)) : (vertices p.labels).card ≤ 4 :=
    (vertices_card p.labels).trans (Nat.mul_le_mul_left _ p.label_count)
  obtain ⟨B,hb,hc,D,hd,he⟩ := average A _ hv (t:=t)
    (by unfold t;omega) (by unfold t;omega) (by unfold t;omega)
  have hs (i) (hi : i ∈ used B) :
      (finProdFinEquiv.symm i).1 ∈ D ∧ (finProdFinEquiv.symm i).2 ∈ D := by
    obtain ⟨p,hp,hi'⟩ := mem_biUnion.mp hi
    exact ⟨he p hp (mem_union_left _ (mem_image_of_mem _ hi')),
      he p hp (mem_union_right _ (mem_image_of_mem _ hi'))⟩
  have hh : vertices (used B) ⊆ D := union_subset
    (image_subset_iff.mpr fun i hi => (hs i hi).1)
    (image_subset_iff.mpr fun i hi => (hs i hi).2)
  have := card_le_card hh
  exact ⟨B,hb,hc,by unfold t at hd;omega⟩

theorem Pack.charge (h : Pack A) (hk : 0 < k) (hm : threshold k ≤ m)
    (hm' : 201*(12*cost k+37) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    17*(3*k*(m*(m-1)))+k*A.card ≤
      17*((k+257)*(C.size+2)+196*(m*(m-1))) := by
  obtain ⟨B,hb,hs,hv⟩ := cluster A (k:=12*cost k+30) hm'
  obtain ⟨z,G,hg,hc'⟩ := (h.sub hb).rebuild hc
  have h' : 2*(vertices (used B)).card+12*cost k+30 ≤ m := by omega
  have h₁ := Panels.rate hk hm (by omega) (restricted _ z h') (half_free (by omega)) hg
  have h₂ : used B ⊆ arcInputs m := biUnion_subset.mpr (fun p _ => p.label_sub)
  have h₃ : (free (used B)).card+(used B).card = m*(m-1) := by
    rw [free,card_sdiff_add_card_eq_card h₂,card_arcInputs]
  linarith only [h₁,h₃,congrArg (fun x => k*x) h₃,Nat.mul_le_mul_left (k+257) hc',
    Nat.mul_le_mul_left k hs,Nat.zero_le (used B).card,Nat.zero_le B.card]

end QGCT.Quantum.Surplus
