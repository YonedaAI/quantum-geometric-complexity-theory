module

public import QGCT.Anchors.Repairs

/-!
# Many genuine ternary contradictions on separate binary records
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
namespace Bundle
variable {s : ℕ} {B : Bundle f d s} {E : Finset Word} {i j : Fin s}
  {g : Word → Bool} {a b c : Word}

structure Failure (B : Bundle f d s) (E : Finset Word) (i : Fin s)
    (g : Word → Bool) (x y z : Word) : Prop where
  first : B.region i x
  second : B.region i y
  third : B.region i z
  unedited : x ∉ E ∧ y ∉ E ∧ z ∉ E
  step : Step (raw d) x y z
  cuts : Adjacent (delta (raw d)) x y z
  detected : conflict x y z (g x) (g y) (g z) = true
  disagrees : g x ≠ (g y || g z)

theorem Failure.region (H : Failure B E i g x y z) {w : Word} (hw : w ∈ [x,y,z]) :
    B.region i w := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact H.first
  · exact H.second
  exact H.third

theorem Failure.separate {g' : Word → Bool} {E' : Finset Word} (H : Failure B E i g x y z)
    (H' : Failure B E' j g' a b c) (hne : i ≠ j) :
    List.Disjoint [x,y,z] [a,b,c] :=
  fun _ hx hy => hne (B.unique (H.region hx) (H'.region hy))

theorem failure (hd : 0 < d) (hi : i ∈ B.spared E)
    (hc : Calibrated {x | g x = true})
    (he : g (source (B.pos i)) = g (source (B.neg i))) :
    ∃ x y z, Failure B E i g x y z := by
  have produce {v : BitString d} (hv : v = B.pos i ∨ v = B.neg i)
      (h : ¬Right {x | g x = true} (source v)) :
      ∃ x y z, Failure B E i g x y z := by
    obtain ⟨x,y,z,hb,hx,hy,hz⟩ := force hd hc h
    have hr (w : Word) (hw : marked v w) : B.region i w :=
      hv.elim (fun h => .inl (h ▸ hw)) (fun h => .inr (h ▸ hw))
    refine ⟨x,y,z,hr _ hx,hr _ hy,hr _ hz,
      ⟨B.untouched hi (hr _ hx),B.untouched hi (hr _ hy),B.untouched hi (hr _ hz)⟩,
      hb.1,hb.1.adjacent,hb.executable,?_⟩
    exact fun he => hb.2 (by simp [he])
  by_cases h : g (source (B.pos i)) = true
  · apply produce (.inr rfl)
    exact fun hn => B.no i (hn.mp (he.symm.trans h))
  apply produce (.inl rfl)
  exact fun hp => h (hp.mpr (B.yes i))

end Bundle
end QGCT.Anchors
