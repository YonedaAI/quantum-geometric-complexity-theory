module

public import QGCT.Triples.Survival
public import QGCT.Triples.Errors
public import QGCT.Joint.Obstruction

/-!
# Simultaneous deletion, quantum query and reconstruction lower bounds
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

variable {A : Test} {φ : Formula} {S T : Finset ℕ} {E : Finset Word}
  {answer : Bool → Bool} {g : Word → Bool}

def Faults (C : Slice A f φ S) (E : Finset Word) :=
  ∃ X Y Z : ℕ → Word,
    (∀ i ∈ S, Failure C i (X i) (Y i) (Z i)) ∧
    (∀ i ∈ S, ∀ w ∈ [X i,Y i,Z i], w ∉ E) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → List.Disjoint [X i,Y i,Z i] [X j,Y j,Z j]

theorem faults (C : Slice A f φ S) (h : φ.IsExactThreeDistinct)
    (hc : Calibrated {x | f x = true}) (ht : S ⊆ clean A φ T E) : C.Faults E := by
  choose! X Y Z H using fun i hi => C.failure h hc (i:=i) hi
  refine ⟨X,Y,Z,H,fun i hi _ hw => untouched (ht hi) ((H i hi).tagged hw),?_⟩
  exact fun i hi j hj hne _ hw hw' =>
    hne (C.distinct hi hj ((H i hi).tagged hw) ((H j hj).tagged hw'))

variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
variable {v : Langlands.Arithmetic.Place K} {D : Type*} [PseudoMetricSpace D]

theorem pressure (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (C : Slice A f φ S) (h : φ.IsExactThreeDistinct) (hs : S.card = 2^r) :
    Joint.Pressure K p v u w f (span φ) C.color r := by
  have hp := Joint.pressure (x:=u) (y:=w) K p hv (C.cloud h hs)
  rw [show f (C.cloud h hs).base = C.color from C.off _ (index S hs 0).property] at hp
  exact hp

theorem stable (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (C : Slice A f φ S) (h : φ.IsExactThreeDistinct)
    (hp : ∀ x, x.length = span φ → x ∉ E → g x = answer (f x))
    (ht : 2^r + E.card ≤ S.card) :
    ∃ T : Finset ℕ, T.card = 2^r ∧ T ⊆ clean A φ S E ∧
      ∃ D : Slice A g φ T, D.pos = C.pos ∧ D.neg = C.neg ∧ D.color = answer C.color ∧
        Joint.Pressure K p v u w g (span φ) D.color r ∧
        (Calibrated {x | g x = true} → D.Faults E) := by
  obtain ⟨T,hT,hi,D,he,he',hc⟩ := C.clean_many h hp ht
  exact ⟨T,hT,hi,D,he,he',hc,D.pressure K p hv u w h hT,fun hcal => D.faults h hcal hi⟩

end Slice
end QGCT.Triples
