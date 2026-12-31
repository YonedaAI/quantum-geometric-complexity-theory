module

public import QGCT.Triples.Window

/-!
# How many tagged regions can arbitrary edits affect?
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
variable {A : Test} {φ : Formula} {S E : Finset ℕ} {i j : ℕ}

def region (A : Test) (φ : Formula) (i : ℕ) (x : Word) :=
  ∃ a b, Anchors.Keeps (A.start (size φ) i a b) x

theorem contains (A : Test) (φ : Formula) (i : ℕ) (c : Bool × Bool) :
    region A φ i (reading A φ c i) :=
  ⟨c.1,c.2,tail φ,A.layout φ i c.1 c.2⟩

theorem distinct (C : Slice A f φ S) (hi : i ∈ S) (hj : j ∈ S)
    (hu : region A φ i x) (hv : region A φ j x) : i = j := by
  obtain ⟨a,b,h⟩ := hu
  obtain ⟨c,e,h'⟩ := hv
  exact A.unique (C.bounds _ hi) (C.bounds _ hj) h h'

def clean (A : Test) (φ : Formula) (S : Finset ℕ) (E : Finset Word) :=
  S.filter fun i => ∀ x ∈ E, ¬region A φ i x

theorem spared (C : Slice A f φ S) (E : Finset Word) :
    S.card ≤ (clean A φ S E).card + E.card := by
  let bad := S \ clean A φ S E
  have witness (i : ↥bad) : ∃ x ∈ E, region A φ i.val x := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp i.property
    simpa [clean,hi] using hn
  choose w hw hr using witness
  have hinj : Function.Injective (fun i : ↥bad => (⟨w i,hw i⟩ : ↥E)) := by
    intro i j he
    have h : w i = w j := congrArg Subtype.val he
    exact Subtype.ext (C.distinct (mem_sdiff.mp i.property).1 (mem_sdiff.mp j.property).1
      (hr i) (h.symm ▸ hr j))
  have hle := Fintype.card_le_of_injective _ hinj
  have hsub : clean A φ S E ⊆ S := filter_subset _ _
  simp only [Fintype.card_coe,bad,card_sdiff_of_subset hsub] at hle
  omega

theorem untouched {D : Finset Word} (hi : i ∈ clean A φ S D)
    (hx : region A φ i x) : x ∉ D := fun h => (mem_filter.mp hi).2 x h hx

end Slice
end QGCT.Triples
