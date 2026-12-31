module

public import QGCT.Gap.SampleLibrary
public import QGCT.Gap.SliceMinor
public import QGCT.Voting.Majority

/-!
# A universal library with explicit shared-circuit cost

Every d-row pattern consistent with a truth table occurs in the
library. Each wire costs at most two constants plus the supplied cost
of a degree-bounded polynomial evaluation. Conversely a library on
at least d distinct inputs must contain at least 2^d wires.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Masking

variable {n d c b : ℕ} {p : Pool n → ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

def CompleteSamples (U : Finset (BooleanFunction n)) (d : ℕ) : Prop :=
  ∀ (g : BooleanFunction n) (x : Fin d → BitString n), ∃ f ∈ U, f ∘ x = g ∘ x

theorem CompleteSamples.card_lower {U : Finset (BooleanFunction n)}
    (h : CompleteSamples U d) (hd : d ≤ 2^n) : 2^d ≤ U.card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin d) (β := BitString n) (by simpa [BitString,Fintype.card_fun] using hd)
  let sample := fun f : ↥U => f.val ∘ e
  have hs : Function.Surjective sample := by
    intro a
    let g := Function.extend e a (fun _ => false)
    obtain ⟨f,hf,he⟩ := h g e
    exact ⟨⟨f,hf⟩,he.trans (funext fun i => e.injective.extend_apply a (fun _ => false) i)⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_surjective sample hs

theorem reading_complexity (B : BinaryBasis n K) (j : Fin n) (z : Fin d → K) :
    complexity interpretation (single (reading B j z)) ≤ 2 + evalCost n d := by
  let C : Pool n := {fun _ => false} ∪ {fun _ => true}
  have hc : Synthesis interpretation (inputs n) C 2 :=
    (Synthesis.const false).union (Synthesis.const true)
  have hy : wires B (encode B) ⊆ inputs n ∪ C := by
    rintro _ ⟨i,rfl⟩
    exact Or.inl ⟨i,funext fun x => (coord_encode B i x).symm⟩
  have hz (i : Fin d) : wires B (fun _ : BitString n => z i) ⊆ inputs n ∪ C := by
    rintro _ ⟨k,rfl⟩
    right
    change (fun _ => coord B k (z i)) ∈ C
    cases coord B k (z i) <;> simp [C]
  have he := hc.trans (synthesis_evaluate B (encode B) hy (fun i _ => z i) hz)
  exact (he.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨j,rfl⟩) le_rfl).complexity_le

theorem complete_library (n d : ℕ) (hn : 0 < n) :
    ∃ U : Finset (BooleanFunction n), U.card ≤ librarySize n d ∧ CompleteSamples U d ∧
      ∀ f ∈ U, complexity interpretation (single f) ≤ 2 + evalCost n d := by
  let : NeZero n := ⟨hn.ne'⟩
  let B := wordBasis n
  let : Fintype (WordField n) := Fintype.ofEquiv (BitString n) (encode B)
  let j := (⟨0,hn⟩ : Fin n)
  obtain ⟨U,hu,hh⟩ := sample_library B j d
  refine ⟨U.image (reading B j),card_image_le.trans hu,?_,?_⟩
  · intro g x
    obtain ⟨z,hz,he⟩ := hh g x
    exact ⟨_,mem_image_of_mem _ hz,he⟩
  intro f hf
  obtain ⟨z,_,rfl⟩ := mem_image.mp hf
  exact reading_complexity B j z

theorem finset_cost (U : Finset (BooleanFunction n))
    (hu : ∀ f ∈ U, complexity interpretation (single f) ≤ c) :
    poolCost (U : Pool n) ≤ U.card * c := by
  have he : (U : Pool n) = Set.range (fun f : ↥U => f.val) := by ext f; simp
  rw [he]
  apply (Voting.range_cost _).trans
  simpa using sum_le_sum (s := univ) (fun f : ↥U => fun _ => hu f.val f.property)

theorem GateBudget.bound (hp : GateBudget p b) (S : Pool n) : p S ≤ poolCost S * b := by
  obtain ⟨c,hc⟩ := poolCost_spec S
  have hh := hp.program (S := inputs n) id (fun i => ⟨i,rfl⟩) c
  rw [hp.free,zero_add] at hh
  exact (hp.mono (show S ⊆ interpreted (inputs n) id (available interpretation c)
    from fun f hf => Or.inr ⟨f,hc hf,rfl⟩)).trans hh

def libraryCost (n d : ℕ) := librarySize n d * (2 + evalCost n d)

theorem small_library (n d : ℕ) (hn : 0 < n) :
    ∃ U : Finset (BooleanFunction n), U.card ≤ librarySize n d ∧ CompleteSamples U d ∧
      poolCost (U : Pool n) ≤ libraryCost n d := by
  obtain ⟨U,hs,hc,hw⟩ := complete_library n d hn
  exact ⟨U,hs,hc,(finset_cost U hw).trans (Nat.mul_le_mul_right _ hs)⟩

end QGCT.Gap.Slices
