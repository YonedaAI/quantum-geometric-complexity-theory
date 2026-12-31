module

public import QGCT.Anchors.Shape
public import QGCT.Anchors.Descent

/-!
# An ordered clause-deletion fault preserves all the fixed input signs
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

open Consistency.Width

def marked (v : BitString d) (x : Word) : Prop :=
  ∃ φ, x = encCNF (header v ++ φ)

def fails (F : Set Word) (v : BitString d) (x y z : Word) : Prop :=
  Breach F (raw d) x y z ∧ marked v x ∧ marked v y ∧ marked v z

theorem fails.distinct {v w : BitString d} {a b c : Word} {G : Set Word}
    (h : fails F v x y z) (h' : fails G w a b c) (hne : v ≠ w) :
    List.Disjoint [x,y,z] [a,b,c] := by
  intro u hu hu'
  have select {i j l : Word} {v : BitString d} (hi : u ∈ [i,j,l])
      (hm : marked v i ∧ marked v j ∧ marked v l) : marked v u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact hm.1
    · exact hm.2.1
    exact hm.2.2
  obtain ⟨_,he⟩ := select hu h.2
  obtain ⟨_,he'⟩ := select hu' h'.2
  exact hne (permanent (he.symm.trans he'))

theorem ordered (hc : Calibrated F) {v : BitString d} (s t : Formula)
    (hs : Regular (raw d) 2 (header v ++ s)) (ht : Regular (raw d) 3 t)
    (he : ¬ Right F (encCNF ((header v ++ s) ++ t))) :
    ∃ x y z, fails F v x y z := by
  obtain ⟨x,y,z,h⟩ := ordered_prefix hc (header v) s t hs ht he
  exact ⟨x,y,z,h.breach,h.first,h.second,h.third⟩

theorem force {v : BitString d} (hd : 0 < d) (hc : Calibrated F)
    (he : ¬ Right F (source v)) : ∃ x y z, fails F v x y z :=
  ordered hc [] (links d) (by simpa using head_regular hd v) (tail_regular d)
    (by simpa [source] using he)
end QGCT.Anchors
