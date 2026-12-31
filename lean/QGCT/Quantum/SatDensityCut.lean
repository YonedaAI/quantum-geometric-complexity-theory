module

public import QGCT.Quantum.SatDensityUnits
public import QGCT.Quantum.SatDensityCount
public import QGCT.Quantum.SatDensitySplit

/-!
# Many erroneous supports from one ignored position

An arbitrary set of variable names can be split into two sets within
prescribed cost limits. The two sets need not be disjoint. The union
retains the original set up to a polynomial list of possibilities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {L n P Q : ℕ}
variable {σ : Signature} {C : Circuit σ L 1}

/-- The union forgets which side contains a name, yet still gives a
polynomial bound on the number of antecedents. -/
theorem budget_cut (hp : 11 ≤ P) (hq : 11 ≤ Q) (hs : n+18 ≤ P+Q) :
    (budgetSets n).card ≤
      (budgetSets P).card * (budgetSets Q).card * (32*(P+Q+1)^3) := by
  let pairs := budgetSets P ×ˢ budgetSets Q
  let totals := pairs.image fun z => z.1 ∪ z.2
  have h : ∀ S ∈ budgetSets n, ∃ T ∈ totals, Repair (P+Q) S T := by
    intro S hS
    obtain ⟨U,V,hu,hv,hr⟩ := split_budget_sharp (S:=S) hp hq
      (le_trans (Nat.add_le_add_right (mem_budgetSets.mp hS) _) hs)
    exact ⟨_,mem_image.mpr ⟨(U,V),mem_product.mpr
      ⟨mem_budgetSets.mpr hu,mem_budgetSets.mpr hv⟩,rfl⟩,hr⟩
  have ht : ∀ T ∈ totals, T.card ≤ P+Q := by
    intro T hT
    obtain ⟨⟨U,V⟩,hUV,rfl⟩ := mem_image.mp hT
    obtain ⟨hu,hv⟩ := mem_product.mp hUV
    exact (card_union_le U V).trans (Nat.add_le_add
      ((weight_card _).trans (mem_budgetSets.mp hu))
      ((weight_card _).trans (mem_budgetSets.mp hv)))
  have hc : totals.card ≤ (budgetSets P).card * (budgetSets Q).card :=
    card_image_le.trans_eq (card_product _ _)
  exact (repair_count h ht).trans (Nat.mul_le_mul_right _ hc)

/-- Padding and the switch can introduce names zero and one. These
are already accounted for by the finite ambiguity bound. -/
lemma Repair.pad {S T W : Finset ℕ} (hr : Repair n S T)
    (hlen : n ≤ L) (hl : T ⊆ W) (hu : W ⊆ insert 0 (insert 1 T)) :
    Repair L S W := by
  obtain ⟨k,hk,a,ha,b,hb,hs,ht⟩ := hr
  refine ⟨k,hk.trans hlen,a,insert_subset_insert _ hl ha,
    b,insert_subset_insert _ hl hb,hs.trans (insert_subset_insert _ hl),?_⟩
  intro i hi
  have hm := hu hi
  rcases mem_insert.mp hm with rfl|hm
  · simp
  rcases mem_insert.mp hm with rfl|hm
  · simp
  exact ht hm

lemma fill_blocks {U V : Finset ℕ} (hU : weightOf U + 190 ≤ P)
    (hV : weightOf V + 190 ≤ Q) (he : L = P+22+Q)
    (hi : ∀ i ∈ C.inputSupport, i.val ≠ P+7) (B : Interpretation σ Bool) :
    ∃ x ∈ wrong C B, U ∪ V ⊆ keys x ∧ keys x ⊆ insert 0 (insert 1 (U ∪ V)) := by
  obtain ⟨F,hf,fp,fl,fu⟩ := sunny_pad hU
  obtain ⟨G,hg,gq,gl,gu⟩ := sunny_pad hV
  obtain ⟨x,hx,h⟩ := switched_error (C:=C) hf hg (by rw [fp,gq,he]) (by rw [fp];exact hi) B
  have hh (i) : i ∈ keys x ↔ i ∈ names F ∨ i = 0 ∨ i ∈ names G := by
    simpa only [support_eq,mem_coe,names,List.mem_toFinset] using h i
  refine ⟨x,hx,?_,?_⟩
  · intro i hu
    rw [hh]
    rcases mem_union.mp hu with hl|hr
    · exact .inl (fl hl)
    exact .inr (.inr (gl hr))
  intro i hu
  rw [hh] at hu
  rcases hu with hf'|rfl|hg'
  · exact insert_subset_insert _ (insert_subset_insert _ subset_union_left) (fu hf')
  · simp
  exact insert_subset_insert _ (insert_subset_insert _ subset_union_right) (gu hg')

/-- The width of the error family controls the whole budget at a
constant distance below the bit length. -/
theorem interior_cut (hp : 201 ≤ P) (hq : 201 ≤ Q) (he : L = P+22+Q)
    (hi : ∀ i ∈ C.inputSupport, i.val ≠ P+7) (B : Interpretation σ Bool) :
    (budgetSets (L-420)).card ≤
      ((wrong C B).image keys).card * (32*(L+1)^3) := by
  apply repair_count
  · intro S hS
    have hs := mem_budgetSets.mp hS
    obtain ⟨U,V,hU,hV,hr⟩ := split_budget_sharp (S:=S) (A:=P-190) (B:=Q-190)
      (by omega) (by omega) (by omega)
    obtain ⟨x,hx,hl,hu⟩ := fill_blocks (U:=U) (V:=V) (by omega) (by omega) he hi B
    exact ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,hr.pad (by omega) hl hu⟩
  · intro T hT
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
    exact (weight_card _).trans (valid_weight (mem_filter.mp hx).2.1)

end QGCT.Quantum.SatEntropy
