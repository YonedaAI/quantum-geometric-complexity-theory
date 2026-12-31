module

public import QGCT.Quantum.TidePack
public import QGCT.Quantum.ContourBasin
public import QGCT.Quantum.RidgeClassification

/-!
# Ordering the two ports of a common-source comparison
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


lemma Regular.facing (a : D.Regular k P X Y) (hj : j ∈ D.doubles k X Y)
    (he : D.readers (.input j) ⊆ D.exits v) (c : Bool) :
    ∃ q u, D.Twins j q u ∧ D.Pair q c (.input j) (.gate v) ∧
      D.Pair u (!c) (.input j) (.gate v) := by
  have hs := (mem_sdiff.mp hj).1
  obtain ⟨q,hq⟩ := a.receives hs
  obtain ⟨u,hu⟩ := twins_of_double hj hq
  obtain ⟨r,hr⟩ := a.two (safe_reader hs hq).clear.mass hq (he hq) (by simp)
  obtain ⟨s,hs'⟩ := a.two (safe_reader hs hu.second).clear.mass hu.second
    (he hu.second) (by simp)
  obtain ⟨_,h'⟩ := a.other hs hu hr
  have h : s = !r := hs'.bit h'
  subst s
  by_cases ht : c = r
  · subst c
    exact ⟨q,u,hu,hr,hs'⟩
  have ht' : c = !r := by cases c <;> cases r <;> simp_all
  rw [ht',Bool.not_not]
  exact ⟨u,q,hu.swap,hs',hr⟩

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F)
include a

lemma exterior_port (hj : j ∈ D.doubles k X Y) (ho : j ∉ T) (hv : v ∈ V)
    (he : D.readers (.input j) ⊆ D.exits v) (hq : q ∈ D.readers (.input j)) :
    q ∈ F := by
  have hh : q ∈ D.frontline k X Y := mem_biUnion.mpr ⟨j,hj,hq⟩
  rw [a.border]
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,mem_biUnion.mpr ⟨v,hv,he hq⟩⟩,fun h => ho ?_⟩
  rw [a.labels]
  exact mem_filter.mpr ⟨hj,q,h,hq⟩

lemma exposed (hi : i ∈ D.doubles k X Y) (hg : g ∈ U) (ht : D.Twins i g h) :
    h ∉ U ∪ V := by
  intro he
  rcases mem_union.mp he with h'|h'
  · exact ht.ne (a.unique_leaf i hi g hg h h' ht.first ht.second)
  exact a.below_clear h' (mem_biUnion.mpr ⟨i,hi,ht.second⟩)

lemma exterior_ne (hg : g ∈ F) : g ∉ U ∪ V := by
  intro h
  exact (mem_union.mp h).elim (a.outside_inputs hg) (fun e => a.below_clear e (a.fresh hg))

end FullBasin

end QGCT.Quantum.Residual.Frame
