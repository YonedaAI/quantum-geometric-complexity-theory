module

public import QGCT.Quantum.TripodSchedule

/-!
# A simultaneous bound for the old packing and new local assignments

Any additional collection of mixed local assignments pays its total number of certified gates less three per prescribed input. The extra payments add to the maximal packing and the gates already covered by it.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod


open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Localize
open QGCT.Quantum.Promised (depth)
open scoped Classical

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {M : Assignment A}
  {T : Finset (Fin (m*m))} {H B : Finset (Fin C.size)}

namespace Further

theorem charge (D : Further M T H B) (h : Pack A) (ha : Pruned A)
    (hk : 0 < k) (hm : 12*depth k+30 ≤ m) (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+H.card) ≤
      (k+55512)*C.size+196*(m*(m-1))+3*k*T.card := by
  obtain ⟨S⟩ := D.schedule ha
  have hc' := S.charge hk hm hm' (M.computes hc)
  let Z := (covered A ∪ leftovers A) ∪ H
  have hsub : (keep A H).filter (Binary M.circuit) ⊆ Zᶜ.image main := by
    intro t ht
    obtain ⟨hg,hbin⟩ := mem_filter.mp ht
    obtain ⟨g,hmem,rfl⟩ := mem_image.mp hg
    obtain ⟨h₁,h₂⟩ := notMem_union.mp (mem_compl.mp hmem)
    refine mem_image_of_mem _ (mem_compl.mpr (notMem_union.mpr ⟨notMem_union.mpr ⟨h₁,?_⟩,h₂⟩))
    intro hn
    unfold Binary main at hbin
    rw [original_op] at hbin
    exact not_lt_of_ge hbin (mem_filter.mp (mem_sdiff.mp hn).1).2
  have hd : Disjoint (covered A ∪ leftovers A) H := by
    apply disjoint_left.mpr
    intro g hg hB
    rcases mem_union.mp hg with hg|hg
    · exact D.fresh g hB hg
    exact not_lt_of_ge (D.bin _ hB) (mem_filter.mp (mem_sdiff.mp hg).1).2
  have hr : ((keep A H).filter (Binary M.circuit)).card ≤ Zᶜ.card :=
    (card_le_card hsub).trans card_image_le
  have ht : Z.card = (covered A).card+(leftovers A).card+H.card := by
    rw [card_union_of_disjoint hd,card_union_of_disjoint
      (show Disjoint (covered A) (leftovers A) from sdiff_disjoint.symm)]
  have hz := card_add_card_compl Z
  rw [Fintype.card_fin] at hz
  have hg : (arcInputs m).card ≤ (arcInputs m \ (used A ∪ T)).card+((used A).card+T.card) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le _ _) _)
  rw [card_arcInputs] at hg
  have he := h.bounds
  have hf := covered_count A
  have hs' : M.circuit.size = C.size*12 := rfl
  linarith only [hc',hs',Nat.mul_le_mul_left k hr,congrArg (k*·) ht,
    congrArg (k*·) hz,Nat.mul_le_mul_left k hg,congrArg (k*·) he.1,congrArg (k*·) hf]

end Further

end QGCT.Quantum.Tripod
