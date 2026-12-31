module

public import QGCT.Quantum.TowerPort

/-!
# Earliest change past a set of isolated inversions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b : Bool}

open scoped Classical

variable {S : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}

variable {r : Fin C.size}
variable {J : Finset (Fin C.size)}

def pathLocks (D : Frame C A π) (i : Fin n) :=
  D.locks i ∪ (D.ahead i).biUnion fun g => D.shield (.gate g) ∪ D.context g

lemma path_free (D : Frame C A π) (i : Fin n) : Disjoint (D.pathLocks i) D.active := by
  refine disjoint_union_left.mpr ⟨D.locked_free _,disjoint_left.mpr ?_⟩
  intro q h hq
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (disjoint_union_left.mpr ⟨D.shield_free,D.free _⟩) hg hq

lemma path_allowed (ha : D.aligned) (i : Fin n) : D.pathLocks i ⊆ A := by
  have h (w) : D.shield w ⊆ A := by
    intro q hq
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hq
    exact ha _ hu
  refine union_subset (h _) ?_
  intro q hq
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp hq
  exact union_subset (h _) (ha _) hg

def pathBudget (k P : ℕ) := k*P+(k*P+P)

lemma Port.fee (a : D.Port k i g) (h : D.Bound P) : (D.pathLocks i).card ≤ pathBudget k P := by
  refine (card_union_le _ _).trans (Nat.add_le_add (D.lock_cost h a.cheap) ?_)
  refine (Scope.Masking.Anchors.union_cost (b:=k*P+P) ?_).trans ?_
  · intro q hq
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((D.shield_card h _).trans (Nat.mul_le_mul_right _ (a.before hq).2.2.2.1)) (h q))
  simpa using Nat.mul_le_mul_right (k*P+P) a.ahead_one

variable {f' : Fin n → Fin C.size}

def Routes (D : Frame C A π) (k : ℕ) (f' : Fin n → Fin C.size) (S : Finset (Fin n)) :=
  ∀ i ∈ S, Nonempty (D.Port k i (f' i))

lemma Routes.sub (h : D.Routes k f' S) : S ⊆ D.active := fun i hi => (h i hi).some.active

lemma Routes.first (h : D.Routes k f' S) (px : π x) (py : π y) (hv : Varies x y S)
    (hx : ∀ i ∈ S, Fixed x D.z (D.pathLocks i))
    (hg : g ∈ D.live) (ho : g ∉ S.biUnion D.ahead) (he : sig C g x ≠ sig C g y) :
    ∃ i ∈ S, f' i ≤ g ∧ Fixed x D.z (D.context (f' i)) ∧
      Fixed y D.z (D.context (f' i)) ∧ sig C (f' i) x ≠ sig C (f' i) y := by
  let Q := (D.live \ S.biUnion D.ahead).filter fun q => sig C q x ≠ sig C q y
  have hm : g ∈ Q := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,ho⟩,he⟩
  let q := Q.min' ⟨g,hm⟩
  have hq : q ∈ Q := Q.min'_mem _
  obtain ⟨hl,hne⟩ := mem_filter.mp hq
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
  have before (v) (h : v ∈ D.live) (ho : v < q) (h' : sig C v x ≠ sig C v y) :
      ∃ j ∈ S, v ∈ D.ahead j := by
    apply mem_biUnion.mp
    by_contra hf
    exact (Q.min'_le v (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,hf⟩,h'⟩)).not_gt ho
  have hp : D.Shielded x y q := by
    constructor
    · exact fun i hi r hr => hx _ (by_contra fun hn => hi (hv i hn)) _ (mem_union_left _ hr)
    intro v hv ho hn
    obtain ⟨j,hj,hu⟩ := before _ hv ho hn
    exact fun _ h' => hx _ hj _ (mem_union_right _ (mem_biUnion.mpr
      ⟨v,hu,mem_union_left _ h'⟩))
  have hvar : Varies x y D.active := fun _ e => hv _ (fun f => e (h.sub f))
  obtain ⟨w,hw,hh⟩ := D.honest px py hvar hl hp hne
  have hu := D.activate px py hvar _ hp hne
  suffices ∃ i ∈ S, q = f' i by
    obtain ⟨i,hi,ht⟩ := this
    exact ⟨i,hi,ht ▸ Q.min'_le _ hm,ht ▸ hu,ht ▸ D.fixed_other hvar hu,ht ▸ hne⟩
  cases w with
  | input i =>
    have hi : i ∈ S := by_contra fun he => hh (hv _ he)
    exact ⟨i,hi,(h i hi).some.direct (mem_filter.mpr ⟨hl,hw⟩) (fun e =>
      hn (mem_biUnion.mpr ⟨i,hi,e⟩))⟩
  | gate v =>
    obtain ⟨ht,hu⟩ := D.prior _ _ hw
    obtain ⟨i,hi,hv⟩ := before _ ht hu hh
    have he : q ∈ D.exits v := mem_filter.mpr ⟨hl,hw⟩
    rw [((h i hi).some.before hv).2.2.1] at he
    exact ⟨i,hi,mem_singleton.mp he⟩

end QGCT.Quantum.Residual.Frame
