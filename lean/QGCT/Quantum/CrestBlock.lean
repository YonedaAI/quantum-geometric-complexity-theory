module

public import QGCT.Quantum.CrestPrune
public import QGCT.Quantum.SpireSlots

/-!
# Small trees of direct and internal gates
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ} {U V : Finset (Fin C.size)}
    {r t : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- Four direct leaves, three internal sites and their direct boundary.
At most two boundary gates can be mates of the leaves. -/
structure Quad (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) : Prop extends D.Regular k P X Y where
  reserve : D.exhausted (8*P) X Y
  targets : T ⊆ D.doubles k X Y
  four : T.card = 4
  inputs : U.card = 4
  sites : V.card = 3
  marks : U ⊆ D.marks T
  leaves : ∀ g ∈ U, ∃ i ∈ T, ∃ w, D.Pair g b (.input i) w
  below : ∀ g ∈ U, D.exits g ⊆ V
  middle : V ⊆ D.rest k X Y
  clear : ∀ g ∈ V, D.Clear Y g
  prior : ∀ g ∈ V, ∀ q, g ∈ D.exits q → q ∈ U ∪ V
  closes : ∀ g ∈ V, D.exits g ⊆ F ∪ V
  fixed : ∀ g ∈ V, D.FixedAt P T b 7 (.gate g) b
  range : ∀ g ∈ F, ∃ v ∈ V, g ∈ D.exits v
  direct : F ⊆ D.frontline k X Y
  separate : Disjoint F U
  min : 2 ≤ F.card
  back : (F ∩ D.marks T).card ≤ 2
  last : (F ∩ D.marks T).card = 2 → ∀ g ∈ F, ∀ i w, D.Pair g b (.input i) w → ∀ t ∈ U, t < g

lemma FixedAt.reduce (hf : D.FixedAt P T b d p c) (hd : d ≤ 8) :
    D.FixedAt (8*P) T b 1 p c := by
  obtain ⟨R,hR,hr,h⟩ := hf
  exact ⟨R,hR,hr.trans (by rw [one_mul];exact Nat.mul_le_mul_right _ hd),h⟩

lemma safe_front (hg : g ∈ D.frontline k X Y) : D.Safe Y 5 g := by
  obtain ⟨i,hi,r,hr⟩ := front hg
  exact safe_reader hi hr.first

lemma Rules.same_gate (a : D.Rules P X Y) (hi : i ∈ D.doubles k X Y)
    (hg : D.Pair g b (.input i) p) (hh : D.Pair h b (.input i) w) : g = h := by
  by_contra hn
  obtain ⟨_,ht⟩ := a.other (mem_sdiff.mp hi).1 ⟨hg.left,hh.left,hn⟩ hg
  have := hh.bit ht
  cases b <;> cases this

lemma Rules.marks_paid (a : D.Rules P X Y) (h : T ⊆ D.doubles k X Y) (b : Bool) :
    D.marks T ⊆ D.paid P Y T b := by
  intro g hg
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
  exact a.direct (safe_reader (mem_sdiff.mp (h hi)).1 he).clear he hi b

namespace Quad

variable (a : D.Quad k P X Y T b U V F)

include a

lemma upper : U ⊆ D.frontline k X Y := a.marks.trans (marked_front a.targets)

lemma below_clear (hg : g ∈ V) : g ∉ D.frontline k X Y := (mem_sdiff.mp (a.middle hg)).2

lemma grade : D.Rules (8*P) X Y :=
  ⟨a.standard,a.aligned,fun g => (a.bound g).trans (by omega),a.reserve.full⟩

lemma gate_rule (hg : g ∈ F) :
    ∃ i ∈ D.doubles k X Y, ∃ c v, v ∈ V ∧ D.Pair g c (.input i) (.gate v) := by
  obtain ⟨i,hi,r,hr⟩ := front (a.direct hg)
  obtain ⟨v,hv,he⟩ := a.range _ hg
  obtain ⟨c,hp⟩ := a.two (safe_front (a.direct hg)).clear.mass hr.first he (by simp)
  exact ⟨i,double_of_twins hi hr,c,v,hv,hp⟩

lemma gate_out (hg : g ∈ F) (hh : h ∈ D.exits g) : h ∈ D.rest k X Y \ V := by
  refine mem_sdiff.mpr ⟨a.external (a.direct hg) hh,fun h => ?_⟩
  rcases mem_union.mp (a.prior _ h _ hh) with e|e
  · exact disjoint_left.mp a.separate hg e
  exact a.below_clear e (a.direct hg)

lemma enter (hg : g ∈ V) : g ∈ D.paid (8*P) Y T b :=
  (Saved.fixed ((a.fixed _ hg).reduce (by decide)) (by decide)).mem (a.clear _ hg)

lemma boundary (hg : g ∈ F) : g ∈ D.paid (8*P) Y T b := by
  obtain ⟨v,hv,he⟩ := a.range _ hg
  exact a.grade.earn (safe_front (a.direct hg)).clear he
    ((a.fixed _ hv).reduce (by decide)) (by decide)

lemma leaf_count : (D.marks T).card = 8 := by
  have := independent.count a.toRegular.independent a.targets
  rw [a.four] at this
  have h (i) (hi : i ∈ T) : (D.readers (.input i)).card ≤ 2 := by
    obtain ⟨g,hg⟩ := a.receives (mem_sdiff.mp (a.targets hi)).1
    obtain ⟨h,ht⟩ := twins_of_double (a.targets hi) hg
    rw [a.twins (mem_sdiff.mp (a.targets hi)).1 ht]
    exact card_le_two
  apply le_antisymm _ this
  exact (Scope.Masking.Anchors.union_cost h).trans (by rw [a.four])

lemma small : (D.paid (8*P) Y T b).card ≤ 15 :=
  a.reserve.four (fun _ h => active_selected (mem_sdiff.mp (a.targets h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (a.targets h)).1) a.four b

end Quad

end QGCT.Quantum.Residual.Frame
