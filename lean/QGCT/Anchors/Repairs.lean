module

public import QGCT.Anchors.Bundle

/-!
# Independent supports for deletion tests survive arbitrary edited words
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

namespace Bundle
variable {s : ℕ} (B : Bundle f d s) {i j : Fin s}

/-- All formula words with one of the two binary prefixes of pair i. -/
def region (i : Fin s) (w : Word) :=
  marked (B.pos i) w ∨ marked (B.neg i) w

theorem unique (hi : B.region i x) (hj : B.region j x) : i = j := by
  rcases hi with ⟨a,ha⟩|⟨a,ha⟩ <;> rcases hj with ⟨b,hb⟩|⟨b,hb⟩
  · exact B.pos_inj (permanent (ha.symm.trans hb))
  · exact False.elim (B.opposed i j (permanent (ha.symm.trans hb)))
  · exact False.elim (B.opposed j i (permanent (hb.symm.trans ha)))
  exact B.neg_inj (permanent (ha.symm.trans hb))

def spared (E : Finset Word) := univ.filter fun i => ∀ w ∈ E, ¬B.region i w

theorem count (E : Finset Word) : s ≤ (B.spared E).card + E.card := by
  let damaged := (univ : Finset (Fin s)) \ B.spared E
  have hf (i : ↥damaged) : ∃ w ∈ E, B.region i.val w := by
    have hn := (mem_sdiff.mp i.property).2
    simpa [spared] using hn
  choose w hw hh using hf
  have hinj : Function.Injective (fun i : ↥damaged => (⟨w i,hw i⟩ : ↥E)) := by
    intro i j he
    have h : w i = w j := congrArg Subtype.val he
    exact Subtype.ext (B.unique (hh i) (h.symm ▸ hh j))
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe,damaged,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at hle
  omega

theorem untouched {E : Finset Word} (hi : i ∈ B.spared E) (hx : B.region i x) : x ∉ E :=
  fun he => (mem_filter.mp hi).2 x he hx

end Bundle
end QGCT.Anchors
