module

public import QGCT.Triples.Protect

/-!
# One unchanged class supplies the quantum tests after relabeling
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

namespace Slice
variable {A : Test} {φ : Formula} {S T : Finset ℕ} {i j : ℕ} {E : Finset Word}
  {answer : Bool → Bool} {g : Word → Bool}

theorem select (C : Slice A f φ S) (h : φ.IsExactThreeDistinct)
    (hp : ∀ x, x.length = span φ → x ∉ E → g x = answer (f x))
    (ht : T ⊆ clean A φ S E) :
    ∃ D : Slice A g φ T, D.pos = C.pos ∧ D.neg = C.neg ∧ D.color = answer C.color := by
  have hs : T ⊆ S := ht.trans (filter_subset _ _)
  have keep (i : ℕ) (hi : i ∈ T) (c : Bool × Bool) :
      g (reading A φ c i) = answer (f (reading A φ c i)) :=
    hp _ (A.length h i c.1 c.2) (untouched (ht hi) (contains A φ i c))
  exact ⟨⟨C.pos,C.neg,answer C.color,C.truth,C.falsehood,C.moves,
    fun i hi => (keep i hi _).trans (congrArg answer (C.on _ (hs hi))),
    fun i hi => (keep i hi _).trans (congrArg answer (C.off _ (hs hi))),
    fun i hi => C.bounds _ (hs hi)⟩,rfl,rfl,rfl⟩

def index (S : Finset ℕ) (h : S.card = 2^r) : Fin (2^r) ≃ ↥S :=
  (finCongr (h.symm.trans (Fintype.card_coe _).symm)).trans (Fintype.equivFin _).symm

def cloud (C : Slice A f φ S) (h : φ.IsExactThreeDistinct) (hs : S.card = 2^r) :
    Relay.Cloud f (span φ) (2^r) where
  base := reading A φ C.neg (index S hs (0 : Fin (2^r)))
  sample i := reading A φ C.pos (index S hs i)
  base_length := A.length h _ _ _
  sample_length _ := A.length h _ _ _
  dark := C.falsehood _
  light _ := C.truth _
  same i := (C.on _ (index S hs i).property).trans (C.off _ (index S hs 0).property).symm
  orthogonal i j _ hu hv := (index S hs).injective (Subtype.ext
    (A.disjoint (C.bounds _ (index S hs i).property) (C.bounds _ (index S hs j).property) hu hv))

theorem clean_many (C : Slice A f φ S) (h : φ.IsExactThreeDistinct)
    (hp : ∀ x, x.length = span φ → x ∉ E → g x = answer (f x))
    (ht : 2^r + E.card ≤ S.card) :
    ∃ T : Finset ℕ, T.card = 2^r ∧ T ⊆ clean A φ S E ∧
      ∃ D : Slice A g φ T, D.pos = C.pos ∧ D.neg = C.neg ∧ D.color = answer C.color := by
  have hc := C.spared E
  obtain ⟨T,hT,hT'⟩ := exists_subset_card_eq
    (show 2^r ≤ (clean A φ S E).card by omega)
  exact ⟨T,hT',hT,C.select h hp hT⟩

end Slice
end QGCT.Triples
