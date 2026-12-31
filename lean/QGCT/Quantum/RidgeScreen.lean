module

public import QGCT.Quantum.SpireRails

/-!
# Agreement outside a set with a matched boundary
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q v : Fin C.size}
    {w : Wire n C.size} {H : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ}
    {f : Form (Wire n C.size)} {U : Finset (Fin C.size)} {t : Fin C.size}

open scoped Classical

/-- Guards needed to compare two inputs through an arbitrary set of gates.
They include the contexts of all boundary sites. -/
def screenPins (D : Frame C A π) (S : Finset (Fin n)) (U H : Finset (Fin C.size)) :=
  S.biUnion D.locks ∪ U.biUnion (fun g => D.shield (.gate g)) ∪ H.biUnion D.context

lemma screenPins_free (D : Frame C A π) (S : Finset (Fin n)) (U H : Finset (Fin C.size)) :
    Disjoint (D.screenPins S U H) D.active := by
  apply disjoint_left.mpr
  intro i hi hu
  rcases mem_union.mp hi with hm|hm
  · rcases mem_union.mp hm with ht|ht
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
      exact disjoint_left.mp (D.locked_free _) hj hu
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp ht
    exact disjoint_left.mp D.shield_free hg hu
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp hm
  exact disjoint_left.mp (D.free _) hg hu

lemma screenPins_allowed (ha : D.aligned) :
    D.screenPins S U H ⊆ A := by
  have hh (w) : D.shield w ⊆ A := by
    intro i hi
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hi
    exact ha _ hg
  exact union_subset (union_subset (biUnion_subset.mpr (fun _ _ => hh _))
    (biUnion_subset.mpr (fun _ _ => hh _))) (biUnion_subset.mpr (fun _ _ => ha _))

lemma screenPins_card (hb : D.Bound P) (hs : ∀ i ∈ S, D.expense (.input i) ≤ k)
    (hg : ∀ g ∈ U, D.expense (.gate g) ≤ k) :
    (D.screenPins S U H).card ≤ (S.card+U.card)*(k*P) + H.card*P := by
  rw [add_mul]
  have hu (g) (h : g ∈ U) : (D.shield (.gate g)).card ≤ k*P :=
    (D.shield_card hb _).trans (Nat.mul_le_mul_right _ (hg _ h))
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (Scope.Masking.Anchors.union_cost
      (fun _ h => D.lock_cost hb (hs _ h))) (Scope.Masking.Anchors.union_cost hu)))
    (Scope.Masking.Anchors.union_cost (fun _ _ => hb _)))

lemma screenPins_lock (hx : Fixed x D.z (D.screenPins S U H)) (hi : i ∈ S) :
    Fixed x D.z (D.locks i) :=
  fun _ h => hx _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨_,hi,h⟩)))

lemma screenPins_gate (hx : Fixed x D.z (D.screenPins S U H)) (hg : g ∈ H) :
    Fixed x D.z (D.context g) :=
  fun _ h => hx _ (mem_union_right _ (mem_biUnion.mpr ⟨_,hg,h⟩))

lemma screenPins_move (hx : Fixed x D.z (D.screenPins S U H)) (hs : T ⊆ D.active) (hv : Varies x y T) :
    Fixed y D.z (D.screenPins S U H) := fun _ h =>
  (hv _ (fun he => disjoint_left.mp (D.screenPins_free _ _ _) h (hs he))).symm.trans (hx _ h)

theorem screened (h : S ⊆ D.active)
    (hu : D.marks S ⊆ U ∪ H) (hc : ∀ g ∈ U, D.exits g ⊆ U ∪ H)
    (px : π x) (py : π y) (hv : Varies x y S) (hx : Fixed x D.z (D.screenPins S U H))
    (hh : ∀ g ∈ H, sig C g x = sig C g y) (hg : g ∈ D.live) (ho : g ∉ U) :
    sig C g x = sig C g y := by
  by_contra he
  let Q := (D.live \ U).filter fun q => sig C q x ≠ sig C q y
  have hm : g ∈ Q := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,ho⟩,he⟩
  let q := Q.min' ⟨g,hm⟩
  have hq : q ∈ Q := Q.min'_mem _
  obtain ⟨hl,hne⟩ := mem_filter.mp hq
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
  have before (v) (h : v ∈ D.live) (ho : v < q) (h' : sig C v x ≠ sig C v y) :
      v ∈ U := by
    by_contra hf
    exact (Q.min'_le v (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,hf⟩,h'⟩)).not_gt ho
  have hp : D.Shielded x y q := by
    constructor
    · exact fun _ hi => screenPins_lock hx (by_contra fun hn => hi (hv _ hn))
    intro v h' ho hn t ht
    exact hx _ (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨v,before _ h' ho hn,ht⟩)))
  have hvar : Varies x y D.active := fun _ e => hv _ (fun f => e (h f))
  obtain ⟨w,hw,hh'⟩ := D.honest px py hvar hl hp hne
  have h₁ : q ∈ U ∪ H := by
    cases w with
    | input i =>
      have hi : i ∈ S := by_contra fun he => hh' (hv _ he)
      exact hu (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,hw⟩⟩)
    | gate v =>
      obtain ⟨ht,hu⟩ := D.prior _ _ hw
      exact hc _ (before _ ht hu hh') (mem_filter.mpr ⟨hl,hw⟩)
  exact hne (hh _ ((mem_union.mp h₁).resolve_left hn))

end QGCT.Quantum.Residual.Frame
