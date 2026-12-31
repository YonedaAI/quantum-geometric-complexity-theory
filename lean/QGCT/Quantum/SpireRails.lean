module

public import QGCT.Quantum.SpireReturn

/-!
# Local activation up to the first gate outside the chosen readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q u v : Fin C.size}
    {w : Wire n C.size} {S : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {U : Finset (Fin C.size)} {r : Fin C.size}

open scoped Classical

def rails (D : Frame C A π) (i : Fin n) :=
  D.locks i ∪ (D.readers (.input i)).biUnion fun g => D.shield (.gate g)

lemma rails_free (D : Frame C A π) (i : Fin n) : Disjoint (D.rails i) D.active := by
  refine disjoint_union_left.mpr ⟨D.locked_free _,disjoint_left.mpr ?_⟩
  intro q h hq
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp h
  exact disjoint_left.mp D.shield_free hg hq

lemma rails_allowed (ha : D.aligned) (i : Fin n) : D.rails i ⊆ A := by
  have h (w) : D.shield w ⊆ A := by
    intro q hq
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hq
    exact ha _ hu
  exact union_subset (h _) (biUnion_subset.mpr fun _ _ => h _)

lemma Return.fee (a : D.Return k i q) (h : D.Bound P) :
    (D.rails i).card ≤ 3*(k*P) := by
  have hc : (D.readers (.input i)).card ≤ 2 := by rw [a.all];exact card_le_two
  have hp (g) (hg : g ∈ D.readers (.input i)) :
      (D.shield (.gate g)).card ≤ k*P :=
    (D.shield_card h _).trans (Nat.mul_le_mul_right _ (a.costs _ hg))
  have ht := (Scope.Masking.Anchors.union_cost hp).trans (Nat.mul_le_mul_right _ hc)
  exact (card_union_le _ _).trans ((Nat.add_le_add (D.lock_cost h a.cheap) ht).trans (by omega))

lemma first_outside (h : S ⊆ D.active) (hz : U ⊆ D.marks S)
    (px : π x) (py : π y) (hv : Varies x y S)
    (hx : ∀ i ∈ S, Fixed x D.z (D.rails i))
    (hg : g ∈ D.live) (ho : g ∉ U) (he : sig C g x ≠ sig C g y) :
    ∃ v ≤ g, v ∉ U ∧ sig C v x ≠ sig C v y ∧
      (v ∈ D.marks S ∨ ∃ r ∈ U, v ∈ D.exits r) := by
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
    · exact fun i hi r hr => hx _ (by_contra fun hn => hi (hv i hn)) _ (mem_union_left _ hr)
    intro v hv ho hn
    obtain ⟨j,hj,hu⟩ := mem_biUnion.mp (hz (before _ hv ho hn))
    exact fun _ h' => hx _ hj _ (mem_union_right _ (mem_biUnion.mpr ⟨v,hu,h'⟩))
  have hvar : Varies x y D.active := fun _ e => hv _ (fun f => e (h f))
  obtain ⟨w,hw,hh⟩ := D.honest px py hvar hl hp hne
  refine ⟨q,Q.min'_le _ hm,hn,hne,?_⟩
  cases w with
  | input i =>
    have hi : i ∈ S := by_contra fun he => hh (hv _ he)
    exact Or.inl (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,hw⟩⟩)
  | gate v =>
    obtain ⟨ht,hu⟩ := D.prior _ _ hw
    exact Or.inr ⟨v,before _ ht hu hh,mem_filter.mpr ⟨hl,hw⟩⟩

end QGCT.Quantum.Residual.Frame
