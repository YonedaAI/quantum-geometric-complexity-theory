module

public import QGCT.Quantum.PromisedCombine

/-!
# A disjoint budget for single readers

A single reader outside the first incoming layer contributes an
available binary gate. Other single readers can be marked directly
by their raw inputs in that layer, without further loss.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Guard
open QGCT.Quantum.Guard.Chart QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {m k : ℕ} {C : Circuit signature (m*m) 1} {P : BitString (m*m) → Prop}
  {z : BitString (m*m)} {T : Finset (Fin (m*m))} {H : Finset (Fin C.size)}

open QGCT.Quantum.Localize QGCT.Quantum.Frontier

variable {A : Finset (Gain C (arcInputs m))} {g : Fin C.size}

open QGCT.Quantum.Ports

variable {i j : Fin (m*m)} {w : Wire (m*m) C.size}

def clean (A : Finset (Gain C (arcInputs m))) :=
  (Bridge.singles C \ used A).filter (fun i => Wire.input i ∉ layer A 1)

lemma clean_sub (A : Finset (Gain C (arcInputs m))) : clean A ⊆ Bridge.singles C :=
  (filter_subset _ _).trans sdiff_subset

lemma available (hi : i ∈ clean A) (e : Reads C i g) : Available A g := by
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  have hu := (mem_sdiff.mp hi).2
  refine ⟨?_,((safe_input hu hn).gate e).binary⟩
  intro hg
  have he : Wire.input i ∈ externalWires A :=
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨g,hg,e⟩,mt input_inside.mp hu⟩
  exact hn (mem_biUnion.mpr ⟨.input i,mem_union_left _ (mem_union_left _ he),
    mem_singleton_self _⟩)

def omitted (A : Finset (Gain C (arcInputs m))) :=
  arcInputs m \ (selected A ∪ clean A ∪ used A ∪ Brief.fused C (arcInputs m) 3)

lemma dichotomy (hi : i ∈ omitted A) :
    i ∈ rest A ∨ Wire.input i ∈ layer A 1 := by
  by_cases h : Wire.input i ∈ layer A 1
  · exact Or.inr h
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
  simp only [mem_union,not_or] at h₂
  refine Or.inl (mem_sdiff.mpr ⟨h₁,?_⟩)
  simp only [mem_union,not_or]
  exact ⟨⟨⟨h₂.1.1.1,fun he => h₂.1.1.2 (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨he,h₂.1.2⟩,h⟩)⟩,h₂.1.2⟩,h₂.2⟩

def Tags (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) (w : Wire (m*m) C.size) :=
  (i ∈ rest A ∧ Marks A i w) ∨ w = .input i

lemma tag (hi : i ∈ omitted A) : ∃ w ∈ layer A 1, Tags A i w := by
  rcases dichotomy hi with h|h
  · obtain ⟨w,hw,he⟩ := marker h
    exact ⟨w,hw,Or.inl ⟨h,he⟩⟩
  exact ⟨_,h,Or.inr rfl⟩

lemma unique_tag (hm : 30 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (a : Frame A) (ei : Tags A i w) (ej : Tags A j w) : i = j := by
  rcases ei with ⟨hi,hi'⟩|rfl
  · rcases ej with ⟨hj,hj'⟩|rfl
    · exact one_mark hm hc a hi hj hi' hj'
    exact hi'
  rcases ej with ⟨_,hj'⟩|hj'
  · exact Eq.symm hj'
  exact Wire.input.inj hj'

theorem coverage (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (a : Frame A) :
    m*(m-1) ≤ (selected A).card+(clean A).card+(used A).card+
      2*(externalWires A).card+2*(leftovers A).card+8*m+12 := by
  choose f hf he using fun i : ↥(omitted A) => tag i.property
  have hi : Function.Injective f := by
    intro i j h
    exact Subtype.ext (unique_tag hm hc a (he i) (h.symm ▸ he j))
  have hs : univ.image f ⊆ layer A 1 := image_subset_iff.mpr fun i _ => hf i
  have h : (omitted A).card ≤ (layer A 1).card := by
    simpa [card_image_of_injective _ hi] using card_le_card hs
  let S := selected A ∪ clean A
  let T := Brief.fused C (arcInputs m) 3
  have he : (arcInputs m).card ≤ (omitted A).card+(S ∪ used A ∪ T).card :=
    card_le_card_sdiff_add_card
  rw [card_arcInputs] at he
  have hb : S.card ≤ (selected A).card+(clean A).card := card_union_le _ _
  have ht : T.card ≤ 8*m+2^3 := Brief.hamiltonian_fused hm hc 3
  have := card_union_le S (used A)
  have := card_union_le (S ∪ used A) T
  have := layer_count A 1
  have := incoming_count A
  omega

theorem structure_count (a : Rigid A) (hs : ∀ p ∈ A, Capped p) (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    10*(m*(m-1))+10*(Bridge.unary C).card ≤ 3*C.size+10*(clean A).card+
      146*(A.card+(extra A).card+(leftovers A).card)+80*m+120 := by
  have := (independent a).reserved_price
  have := coverage hm hc a.toFrame
  have := exposure a.toPack hs
  have := a.bounds
  omega

end QGCT.Quantum.Promised
