module

public import QGCT.Catalog.Palette

/-!
# Combining disjoint palettes

Each choice of an ordered list of distinct left-right pairs gives a fresh
menu of disjunctions. The two child histories and the new outputs together
determine all the choices.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Palette

variable {S : Pool m}

abbrev Selections (k g : ℕ) := Fin g ↪ Fin k × Fin k

variable (P Q : Palette S k) (h : Disjoint P.region Q.region) (g : ℕ)

def mergedHistory (t : (P.Label × Q.Label) × Selections k g) :
    (P.Slot ⊕ Q.Slot) ⊕ Fin g → BooleanFunction m :=
  Sum.elim (Sum.elim (P.history t.1.1) (Q.history t.1.2))
    (P.mix Q t.1.1 t.1.2 ∘ t.2)

theorem merged_unique (hd : Disjoint P.region Q.region) :
    Function.Injective (P.mergedHistory Q g) := by
  rintro ⟨⟨a,b⟩,u⟩ ⟨⟨a',b'⟩,v⟩ he
  have ha : a = a' := P.unique (funext fun i => congrFun he (.inl (.inl i)))
  have hb : b = b' := Q.unique (funext fun i => congrFun he (.inl (.inr i)))
  subst a' b'
  exact Prod.ext rfl (Function.Embedding.ext fun i =>
    P.mix_injective Q hd a b (congrFun he (.inr i)))

theorem merged_cost (a : P.Label) (b : Q.Label) (u : Selections k g) :
    Synthesis interpretation S
      (Set.range (P.mix Q a b ∘ u) ∪ Set.range (P.mergedHistory Q g ((a,b),u)))
      (P.cost + Q.cost + g) := by
  let L := Set.range (P.menu a) ∪ Set.range (P.history a)
  let R := Set.range (Q.menu b) ∪ Set.range (Q.history b)
  have hl : Synthesis interpretation S (L ∪ R) (P.cost + Q.cost) :=
    (P.produce a).union (Q.produce b)
  have hs (i : Fin g) : Synthesis interpretation (S ∪ L ∪ R) {(P.mix Q a b ∘ u) i} 1 := by
    have ha : P.menu a (u i).1 ∈ S ∪ L ∪ R := Or.inl (.inr (.inl ⟨_,rfl⟩))
    have hb : Q.menu b (u i).2 ∈ S ∪ L ∪ R := Or.inr (.inl ⟨_,rfl⟩)
    exact (Synthesis.of_mem ha).or (Synthesis.of_mem hb)
  have hu : Synthesis interpretation (S ∪ (L ∪ R)) (Set.range (P.mix Q a b ∘ u)) g := by
    simpa [Set.union_assoc] using Synthesis.family _ (fun _ => 1) hs
  apply (hl.comp hu).mono Set.Subset.rfl _ le_rfl
  rintro f (hf|⟨((i|j)|v),rfl⟩)
  · exact Or.inr hf
  · exact Or.inl (.inl (.inr ⟨i,rfl⟩))
  · exact Or.inl (.inr (.inr ⟨j,rfl⟩))
  exact Or.inr ⟨v,rfl⟩

/-- Pair the menus on disjoint parts of the Boolean cube. -/
def merge (hd : Disjoint P.region Q.region) : Palette S g where
  Label := (P.Label × Q.Label) × Selections k g
  Slot := (P.Slot ⊕ Q.Slot) ⊕ Fin g
  region := P.region ∪ Q.region
  menu := fun t => P.mix Q t.1.1 t.1.2 ∘ t.2
  supported := by
    intro t i x he
    rcases Bool.or_eq_true_iff.mp he with hp|hq
    · exact Or.inl (P.supported _ _ _ hp)
    exact Or.inr (Q.supported _ _ _ hq)
  distinct := fun t => (P.mix_injective Q hd _ _).comp t.2.injective
  history := P.mergedHistory Q g
  unique := P.merged_unique Q g hd
  produce := by
    rintro ⟨⟨a,b⟩,u⟩
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    exact P.merged_cost Q g a b u

theorem cost_merge : (P.merge Q g h).cost = P.cost + Q.cost + g := by
  change Fintype.card ((P.Slot ⊕ Q.Slot) ⊕ Fin g) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
  rfl

theorem choices_merge :
    (P.merge Q g h).choices = P.choices * Q.choices * (k^2).descFactorial g := by
  change Fintype.card ((P.Label × Q.Label) × (Fin g ↪ Fin k × Fin k)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.pow_two]
  rfl

theorem mix_count (hg : 2 * g ≤ k ^ 2) :
    P.choices * Q.choices * (k^2)^g ≤ (P.merge Q g h).choices * 2^g := by
  rw [choices_merge,Nat.mul_assoc (P.choices * Q.choices)]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ((k^2 + 1 - g) * 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ _ := by rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial _ _)

end Palette

end QGCT.Catalog
