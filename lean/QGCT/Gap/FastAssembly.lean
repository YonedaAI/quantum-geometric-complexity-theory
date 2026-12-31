module

public import QGCT.Gap.FastTests

/-!
# Linear circuits for the full family of graph tests

Use the same signal for all appearances of an omitted product. The
input negations are computed once per indexed family. Every test
then combines at most five already supplied signals.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fast

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Colors

variable {V : Type} {G : V → V → Prop} [Fintype V] {M : Model G V}

theorem negatives (y : V → Wire V) (hy : ∀ i, y i ∈ inputs _) :
    Synthesis interpretation (inputs _) (Set.range (negated y)) (Fintype.card V) := by
  have hu (i : V) : Synthesis interpretation (inputs _) {negated y i} 1 :=
    (Synthesis.of_mem (hy i)).not
  simpa only [one_mul] using family _ hu

theorem negative_parts (y : V → Wire V) (hy : ∀ i, y i ∈ inputs _) :
    Synthesis interpretation (inputs _) (parts (negated y)) (4*Fintype.card V+2) := by
  have hu := negatives y hy
  have hv := parts_gates (S := inputs _ ∪ Set.range (negated y)) (negated y)
    (fun i => Or.inr ⟨i,rfl⟩)
  exact (hu.trans hv).mono Set.Subset.rfl Set.Subset.rfl (by omega)

theorem contained_gates (h : Linear M) :
    Synthesis interpretation (inputs _) (Set.range (contained M)) (13*Fintype.card V+12) := by
  have hu := h (inputs _) entries (fun i => ⟨_,rfl⟩)
  let U := inputs (arity V V) ∪ products M entries
  have hv (v : V) : Synthesis interpretation U {contained M v} 1 := by
    have ha : inside M entries v ∈ U := Or.inr (Or.inl ⟨v,rfl⟩)
    have hb : tag v ∈ U := Or.inl ⟨_,rfl⟩
    exact (Synthesis.of_mem ha).and (Synthesis.of_mem hb)
  exact (hu.trans (family _ hv)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

theorem below_gates (h : Linear M) :
    Synthesis interpretation (inputs _) (Set.range (below M)) (30*Fintype.card V+18) := by
  let A : Pool (arity V V) := inputs _
  let y := negated (entries (V := V))
  have hy := negatives (entries (V := V)) (fun _ => ⟨_,rfl⟩)
  have hp := hy.trans (h (A ∪ Set.range y) y (fun i => Or.inr ⟨i,rfl⟩))
  have ht := negative_parts (tag (V := V)) (fun _ => ⟨_,rfl⟩)
  have ha := negative_parts (privateA (V := V)) (fun _ => ⟨_,rfl⟩)
  have hb := negative_parts (privateB (V := V)) (fun _ => ⟨_,rfl⟩)
  let U := A ∪ (products M y ∪
    (parts (negated tag) ∪ (parts (negated privateA) ∪ parts (negated privateB))))
  have hw (v : V) : Synthesis interpretation U {below M v} 5 := by
    have h₀ : Model.control ∈ U := Or.inl ⟨_,rfl⟩
    have h₁ : outside M y v ∈ U := Or.inr (Or.inl (Or.inr ⟨v,rfl⟩))
    have h₂ : except (negated tag) v ∈ U :=
      Or.inr (Or.inr (Or.inl (Set.mem_insert_of_mem _ ⟨v,rfl⟩)))
    have h₃ : except (negated privateA) v ∈ U :=
      Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_insert_of_mem _ ⟨v,rfl⟩))))
    have h₄ : whole (negated privateB) ∈ U :=
      Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_insert _ _))))
    exact ((((Synthesis.of_mem h₀).not.and (Synthesis.of_mem h₁)).and
      (Synthesis.of_mem h₂)).and (Synthesis.of_mem h₃)).and (Synthesis.of_mem h₄)
  have hu := hp.union (ht.union (ha.union hb))
  exact (hu.trans (family _ hw)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

end QGCT.Gap.Slices.Fast
