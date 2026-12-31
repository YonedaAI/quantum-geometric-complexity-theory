module

public import QGCT.Quantum.UniversalEstimate

/-!
# Counting functions with restricted values on prescribed arguments
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open scoped Classical

variable {n m k s d : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def maps (S : Finset X) (T : Finset Y) :=
  univ.filter fun f : X → Y => ∀ x ∈ S, f x ∈ T

lemma maps_iff {S : Finset X} {T : Finset Y} {f : X → Y} :
    f ∈ maps S T ↔ ∀ x ∈ S, f x ∈ T := by simp [maps]

lemma maps_card (S : Finset X) (T : Finset Y) :
    (maps S T).card ≤ T.card^S.card * Fintype.card Y ^ (Fintype.card X - S.card) := by
  let r : ↥(maps S T) → (↥S → ↥T) × (↥(Sᶜ) → Y) :=
    fun f => (fun i => ⟨f.val i,(maps_iff.mp f.property) i i.property⟩,fun j => f.val j)
  have hi : Function.Injective r := by
    intro f g e
    apply Subtype.ext
    funext x
    by_cases h : x ∈ S
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst e) ⟨x,h⟩)
    exact congrFun (congrArg Prod.snd e) ⟨x,mem_compl.mpr h⟩
  have hh := Fintype.card_le_of_injective r hi
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl] using hh

lemma maps_bound (S : Finset X) (T : Finset Y) (hy : 0 < Fintype.card Y) :
    ((maps S T).card : ℝ) ≤
      (T.card/Fintype.card Y : ℝ)^S.card * Fintype.card (X → Y) := by
  have hp : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast hy
  have he : Fintype.card X = S.card + (Fintype.card X - S.card) :=
    (Nat.add_sub_of_le (card_le_univ S)).symm
  rw [Fintype.card_fun,Nat.cast_pow,he,pow_add,div_pow,← mul_assoc,
    div_mul_cancel₀ _ (pow_pos hp _).ne']
  exact_mod_cast maps_card S T


end QGCT.Quantum.Universal
