module

public import QGCT.Quantum.RidgeFive

/-!
# The external direct boundary of a saturated component
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q v : Fin C.size} {c : Bool} {Y : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)} {r : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- Name the trapped labels and all external direct sites. -/
structure Halo (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size)) :
    Prop extends D.Bowl k P X Y U V where
  labels : T = D.origins k X Y U
  border : F = D.boundarySet k X Y U V

structure Fringe (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size)) :
    Prop extends D.Five k P X Y U V, D.Halo k P X Y T U V F

namespace Halo

variable (a : D.Halo k P X Y T U V F)

include a

lemma targets : T ⊆ D.doubles k X Y := by rw [a.labels];exact Basin.origins_sub

lemma represented (hi : i ∈ T) : ∃ g ∈ U, g ∈ D.readers (.input i) := by
  rw [a.labels] at hi
  exact (mem_filter.mp hi).2

lemma marks : U ⊆ D.marks T := by rw [a.labels];exact a.marked

lemma total : T.card = U.card := by rw [a.labels,a.inputs]

lemma label_cap : T.card ≤ 6 := by rw [a.total,a.width];have := a.maximum;omega

lemma label_min : 5 ≤ T.card := by rw [a.total,a.width];have := a.minimum;omega

lemma fresh : F ⊆ D.frontline k X Y := by
  rw [a.border]
  exact sdiff_subset.trans inter_subset_left

lemma from_inside (hg : g ∈ F) : ∃ v ∈ V, g ∈ D.exits v := by
  rw [a.border] at hg
  exact mem_biUnion.mp (mem_inter.mp (mem_sdiff.mp hg).1).2

lemma outside_inputs (hg : g ∈ F) : g ∉ U := by
  rw [a.border] at hg
  exact (mem_sdiff.mp hg).2

lemma min : 2 ≤ F.card := by rw [a.border];exact a.lower

lemma internal_clear (hg : g ∈ U ∪ V) : D.Clear Y g :=
  (mem_union.mp hg).elim (fun h => (safe_front (a.direct h)).clear) (fun h => a.clear h)

lemma interior_exits (hg : g ∈ U ∪ V) : D.exits g ⊆ F ∪ (U ∪ V) := by
  rw [a.border]
  exact (mem_union.mp hg).elim
    (fun h => (a.users _ h).trans (subset_union_right.trans subset_union_right)) (fun h => a.closes h)

lemma below_clear (hg : g ∈ V) : g ∉ D.frontline k X Y := (mem_sdiff.mp (a.middle hg)).2

lemma grade : D.Rules (8*P) X Y :=
  ⟨a.standard,a.aligned,fun g => (a.bound g).trans (by omega),a.wide.full⟩

lemma gate_rule (hg : g ∈ F) :
    ∃ i ∈ D.doubles k X Y, ∃ c v, v ∈ V ∧ D.Pair g c (.input i) (.gate v) := by
  obtain ⟨i,hi,r,hr⟩ := front (a.fresh hg)
  obtain ⟨v,hv,he⟩ := a.from_inside hg
  obtain ⟨c,hp⟩ := a.two (safe_front (a.fresh hg)).clear.mass hr.first he (by simp)
  exact ⟨i,double_of_twins hi hr,c,v,hv,hp⟩

lemma gate_out (hg : g ∈ F) (hh : h ∈ D.exits g) : h ∈ D.rest k X Y \ V := by
  refine mem_sdiff.mpr ⟨a.toRules.external (a.fresh hg) hh,fun h => ?_⟩
  rcases mem_union.mp (a.prior h hh) with e|e
  · exact a.outside_inputs hg e
  exact a.below_clear e (a.fresh hg)

lemma dual_count : (D.marks T).card = 2*T.card := by
  have := independent.count a.toRegular.independent a.targets
  have h (i) (hi : i ∈ T) : (D.readers (.input i)).card ≤ 2 := by
    obtain ⟨g,hg⟩ := a.receives (mem_sdiff.mp (a.targets hi)).1
    obtain ⟨h,ht⟩ := twins_of_double (a.targets hi) hg
    rw [a.twins (mem_sdiff.mp (a.targets hi)).1 ht]
    exact card_le_two
  apply le_antisymm _ this
  exact (Scope.Masking.Anchors.union_cost h).trans_eq (Nat.mul_comm _ _)

lemma wrong_side (hg : g ∈ F) (hh : h ∈ D.exits g) : h ∉ U ∪ V := by
  obtain ⟨h',hn⟩ := mem_sdiff.mp (a.gate_out hg hh)
  exact notMem_union.mpr ⟨fun e => (mem_sdiff.mp h').2 (a.direct e),hn⟩

lemma charge (hg : g ∈ D.rest k X Y \ V) (hh : h ∈ D.exits g) (he : h ∈ D.rest k X Y) :
    h ∈ D.rest k X Y \ V := by
  refine mem_sdiff.mpr ⟨he,fun hm => ?_⟩
  rcases mem_union.mp (a.prior hm hh) with h|h
  · exact (mem_sdiff.mp (mem_sdiff.mp hg).1).2 (a.direct h)
  exact (mem_sdiff.mp hg).2 h

lemma free (hg : g ∈ D.rest k X Y \ V) (he : g ∈ D.exits q) : q ∉ U ∪ V := by
  intro hq
  rcases mem_union.mp (a.interior_exits hq he) with h|h
  · exact (mem_sdiff.mp (mem_sdiff.mp hg).1).2 (a.fresh h)
  rcases mem_union.mp h with h|h
  · exact (mem_sdiff.mp (mem_sdiff.mp hg).1).2 (a.direct h)
  exact (mem_sdiff.mp hg).2 h

end Halo

namespace Fringe

variable (a : D.Fringe k P X Y T U V F)

include a

lemma size : T.card = 5 := by rw [a.total,a.five]

lemma leaf_count : (D.marks T).card = 10 := by rw [a.dual_count,a.size]

end Fringe

end QGCT.Quantum.Residual.Frame
