module

public import QGCT.Quantum.OutletWidth
public import QGCT.Quantum.RidgeScreen

/-!
# Isolating the fixed sites of a monotone region
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical

/-- When the pins hold, the old promise is available and the sites
of H have the values prescribed at x. -/
def LocalTest (D : Frame C A π) (x : BitString n) (R : Finset (Fin n))
    (H : Finset (Fin C.size)) (y : BitString n) :=
  Fixed y D.z R → π y ∧ ∀ g ∈ H, sig C g y = sig C g x

/-- Evaluate gates in H by constants on the stronger promise. The old
cause sets are unchanged. The pin set is added to every context so
only its one prescribed setting is required. -/
def restrictAt (D : Frame C A π) (x : BitString n) (H : Finset (Fin C.size))
    (hR : Disjoint R D.active) : Frame C A (D.LocalTest x R H) where
  active := D.active
  sub := D.sub
  live := D.live
  out := D.out
  output := D.output
  keep := D.keep
  z := D.z
  context g := R ∪ D.context g
  free g := disjoint_union_left.mpr ⟨hR,D.free g⟩
  form g := if g ∈ H then .pass (.fixed (sig C g x)) else D.form g
  prior g p := by
    split
    · exact fun e => (notMem_empty _ e).elim
    exact D.prior _ _
  hard g := by
    split
    · exact fun e => (Bool.false_ne_true e).elim
    exact D.hard _
  explain g hg y py hx := by
    obtain ⟨hp,he⟩ := py (fun _ h => hx _ (mem_union_left _ h))
    split
    · exact (he _ (by assumption)).symm
    exact D.explain _ hg _ hp (fun _ h => hx _ (mem_union_right _ h))
  cause := D.cause
  earlier := D.earlier
  covers g := by
    split
    · exact empty_subset _
    exact D.covers _
  inactive g hg y z py pz hv hx := by
    have hy : Fixed y D.z R := fun _ h => hx _ (mem_union_left _ h)
    have hz : Fixed z D.z R := fun i hi =>
      (hv _ (disjoint_left.mp hR hi)).symm.trans (hy i hi)
    exact D.inactive _ hg _ _ (py hy).1 (pz hz).1 hv (fun _ h => hx _ (mem_union_right _ h))

variable (hR : Disjoint R D.active)

lemma restrictAt_eq (hg : g ∉ H) : (D.restrictAt x H hR).form g = D.form g :=
  ite_eq_right hg

lemma restrictAt_pair (hg : g ∉ H) (h : D.Pair g b p w) :
    (D.restrictAt x H hR).Pair g b p w := by
  unfold Pair
  rw [restrictAt_eq hR hg]
  exact h

lemma restrictAt_reads : (D.restrictAt x H hR).readers w ⊆ D.readers w \ H := by
  intro g hg
  obtain ⟨hl,he⟩ := mem_filter.mp hg
  have hn : g ∉ H := by
    intro h
    change w ∈ (if g ∈ H then Form.pass (.fixed (sig C g x)) else D.form g).deps at he
    rw [ite_eq_left h] at he
    exact notMem_empty _ he
  rw [restrictAt_eq hR hn] at he
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,he⟩,hn⟩

lemma restrictAt_shield (hs : D.shield w ⊆ R) : (D.restrictAt x H hR).shield w ⊆ R := by
  intro i hi
  obtain ⟨s,hs',he⟩ := mem_biUnion.mp hi
  exact (mem_union.mp he).elim id (fun e => hs (mem_biUnion.mpr ⟨_,hs',e⟩))

end QGCT.Quantum.Residual.Frame
