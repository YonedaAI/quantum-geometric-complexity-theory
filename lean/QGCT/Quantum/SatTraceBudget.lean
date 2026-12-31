module

public import QGCT.Quantum.SatTraceRoute

/-!
# Charging AND overlap along paths, with arbitrary exceptional positions
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {N : Type} {C : NNF (Fin (width p)) N}
    {v l r : N} {z : Wire n k}

variable {L : ℕ}

/-- Outside a fixed exceptional set of input positions, each AND charges
the cardinality of the intersection of its children's supports. At OR the
charge is zero. A budget bounds the sum on every downward path. -/
structure Budget (C : NNF (Fin L) N) (Z : Finset (Fin L)) (a : N → ℕ) : Prop where
  prod : ∀ v l r, C.gate v = .and l r →
    max (a l) (a r) + ((C.vars l ∩ C.vars r) \ Z).card ≤ a v
  choice : ∀ v l r, C.gate v = .or l r → max (a l) (a r) ≤ a v

variable {Z : Finset (Fin (width p))} {a : N → ℕ}

lemma inter_step (U S T Z : Block n k) (hi : S ⊆ U) (P : Block n k) :
    ((S ∩ (P ∪ T)) \ Z).card ≤ ((U ∩ P) \ Z).card + ((S ∩ T) \ Z).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro w hw
  obtain ⟨hi',hz⟩ := mem_sdiff.mp hw
  obtain ⟨hs,ht⟩ := mem_inter.mp hi'
  rcases mem_union.mp ht with hp|ht
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi hs,hp⟩,hz⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hs,ht⟩,hz⟩)

lemma Budget.prod_step (hb : Budget C Z a)
    (hg : C.gate v = .and l r ∨ C.gate v = .and r l)
    (h₀ : ((scope p C v ∩ S) \ pull p Z).card + a v ≤ m) :
    ((scope p C l ∩ (S ∪ scope p C r)) \ pull p Z).card + a l ≤ m := by
  have ht : a l + ((C.vars l ∩ C.vars r) \ Z).card ≤ a v := by
    rcases hg with hg|hg
    · exact le_trans (Nat.add_le_add_right (le_max_left _ _) _) (hb.prod _ _ _ hg)
    rw [inter_comm]
    exact le_trans (Nat.add_le_add_right (le_max_right _ _) _) (hb.prod _ _ _ hg)
  have hu : scope p C v = scope p C l ∪ scope p C r :=
    scope_union (hg.elim Or.inl (fun e => .inr (.inl e)))
  have he : scope p C l ⊆ scope p C v := by rw [hu];exact subset_union_left
  have hs := inter_step _ _ (scope p C r) (pull p Z) he S
  have hp : ((scope p C l ∩ scope p C r) \ pull p Z).card ≤
      ((C.vars l ∩ C.vars r) \ Z).card := by
    have eq : (scope p C l ∩ scope p C r) \ pull p Z =
        pull p ((C.vars l ∩ C.vars r) \ Z) := by ext;simp [scope]
    rw [eq]
    exact pull_card _ _
  omega

lemma Budget.choice_step (hb : Budget C Z a)
    (hg : C.gate v = .or l r ∨ C.gate v = .or r l)
    (h₀ : ((scope p C v ∩ S) \ pull p Z).card + a v ≤ m) :
    ((scope p C l ∩ S) \ pull p Z).card + a l ≤ m := by
  have ht : a l ≤ a v := by
    rcases hg with hg|hg
    · exact (le_max_left _ _).trans (hb.choice _ _ _ hg)
    exact (le_max_right _ _).trans (hb.choice _ _ _ hg)
  have hu : scope p C v = scope p C l ∪ scope p C r := scope_union (.inr (.inr hg))
  rw [hu] at h₀
  refine (Nat.add_le_add (card_le_card ?_) ht).trans h₀
  exact sdiff_subset_sdiff (inter_subset_inter_right subset_union_left) Subset.rfl

end QGCT.Quantum.SatTrace
