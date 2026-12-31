module

public import QGCT.Quantum.SatConditionalTop
public import QGCT.Quantum.SatWeaveRare
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Independent gate assignments inside public cells
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatRetrieval

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

def active (C : Circuit signature L 1) (e : BitString n → BitString L)
    (x : BitString n) := (shared C).filter fun g => observe C e (.gate g) x = true

lemma active_mem {x : BitString n} {g : Fin C.size} :
    g ∈ active C e x ↔ g ∈ shared C ∧ observe C e (.gate g) x = true := mem_filter

lemma recover_active (C : Circuit signature L 1) (e : BitString n → BitString L) :
    ∃ h : Finset (Fin C.size) → (↥(signals C) → Bool),
      ∀ x, h (active C e x) = record C e (signals C) x := by
  refine ⟨fun s v => decide (v.val ∈ s.image Wire.gate),fun x => ?_⟩
  funext v
  obtain ⟨w,hw⟩ := v
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
  simp [active,record,(mem_shared _).mp hg]

lemma records_le (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) :
    (A.image (record C e (signals C))).card ≤ (A.image (active C e)).card := by
  obtain ⟨h,hh⟩ := recover_active C e
  have he : record C e (signals C) = h ∘ active C e := (funext hh).symm
  rw [he,← image_image]
  exact card_image_le

/-- One row for every binary pattern on the indicated actual gates.
Any values on the other gates are allowed. -/
structure Cube (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) where
  gates : Finset (Fin C.size)
  reused : gates ⊆ shared C
  row : (↥gates → Bool) → BitString n
  inside : ∀ d, row d ∈ A
  answer : ∀ d (g : ↥gates), observe C e (.gate g.val) (row d) = d g

lemma Cube.injective (D : Cube C e A) : Function.Injective D.row := by
  intro d t h
  funext i
  rw [← D.answer d i,← D.answer t i,h]

lemma shattered {S : Finset (Fin C.size)} (hs : (A.image (active C e)).Shatters S) :
    ∃ D : Cube C e A, D.gates = S := by
  have hsub : S ⊆ shared C := by
    obtain ⟨s,hu,hs⟩ := hs.exists_superset
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact hs.trans (filter_subset _ _)
  have ht (d : ↥S → Bool) : ∃ x ∈ A, ∀ i : ↥S, observe C e (.gate i.val) x = d i := by
    let T := (univ.filter fun i => d i = true).image Subtype.val
    have hm : T ⊆ S := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      exact i.property
    obtain ⟨s,hu,hs⟩ := hs hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    refine ⟨x,hx,fun i => ?_⟩
    have h : i.val ∈ S ∩ active C e x ↔ i.val ∈ T := by rw [hs]
    simpa [active_mem,i.property,hsub i.property,T] using h
  choose x hx he using ht
  exact ⟨⟨S,hsub,x,hx,he⟩,rfl⟩


/-- Only gates which can vary in this cell matter here. -/
def variableGates (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) :=
  (shared C).filter fun g => ∃ x ∈ A, ∃ y ∈ A,
    observe C e (.gate g) x ≠ observe C e (.gate g) y

lemma Cube.varies (D : Cube C e A) : D.gates ⊆ variableGates C e A := by
  intro g hg
  refine mem_filter.mpr ⟨D.reused hg,D.row (fun _ => false),D.inside _,
    D.row (fun _ => true),D.inside _,?_⟩
  exact fun h => Bool.false_ne_true ((D.answer (fun _ => false) ⟨g,hg⟩).symm.trans
    (h.trans (D.answer (fun _ => true) ⟨g,hg⟩)))

lemma sparse_family (E : Finset (Fin n)) (h : 2*E.card ≤ t*2^q)
    (D : Finset (Finset (Fin n))) (hs : ∀ u ∈ D, u ⊆ E)
    (hd : ∀ u ∈ D, q*u.card ≤ t) : D.card ≤ 2^(2*t) := by
  let z := Fintype.equivFin ↥E
  let v := fun i => (z.symm i).val
  let enc := fun u : Finset (Fin n) => univ.filter fun i => v i ∈ u
  have hv : Function.Injective v := Subtype.val_injective.comp z.symm.injective
  have he (u) (hu : u ∈ D) : (enc u).image v = u := by
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    intro hj
    let i := z ⟨j,hs u hu hj⟩
    have hi : v i = j := by simp [v,i]
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ hj⟩,hi⟩
  have hi : Set.InjOn enc D := by
    intro u hu w hw h
    exact (he u hu).symm.trans ((congrArg (image v) h).trans (he w hw))
  rw [← card_image_of_injOn hi]
  refine SatWeave.sparse_count (by simpa using h) _ ?_
  intro r hr
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
  rw [← card_image_of_injective _ hv,he u hu]
  exact hd u hu

theorem local_support (hk : 2*(variableGates C e A).card ≤ t*2^q)
    (hc : ∀ D : Cube C e A, q*D.gates.card ≤ t) :
    (A.image (record C e (signals C))).card ≤ 2^(2*t) := by
  refine (records_le C e A).trans ((card_le_card_shatterer _).trans (sparse_family _ hk _ ?_ ?_))
  · intro S hS
    obtain ⟨D,rfl⟩ := shattered (mem_shatterer.mp hS)
    exact D.varies
  intro S hS
  obtain ⟨D,rfl⟩ := shattered (mem_shatterer.mp hS)
  exact hc D

end QGCT.Quantum.SatRetrieval
