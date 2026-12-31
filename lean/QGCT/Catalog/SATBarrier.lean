module

public import QGCT.Catalog.SATCompact
public import QGCT.Catalog.SATTwin
public import CslibFrontier.Computability.Complexity.Classes.P.Finite

/-!
# A permanent false positive for every finite enlargement of the tests

Augment all singleton-clause tests at all lengths with any finite
set of arbitrary words. Some fixed clocked polynomial-time index
passes every resulting test and still misses infinitely many SAT yes
instances. The rank and crossing requirements hold for this index too.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Uniform.Search (base)

def counterCNF (i : ℕ) : CNF ℕ :=
  [[(0,false),(1,false)],[(0,true),(1,true)],[(i+2,true)]]

def counter (i : ℕ) := encCNF (counterCNF i)

theorem counter_inj : Function.Injective counter := by
  intro i j h
  simpa [counterCNF] using encCNF.injective h

theorem counter_yes (i : ℕ) : counter i ∈ sat.language := by
  rw [sat_language]
  change cnfDecoder.decode (encCNF (counterCNF i)) ∈ SAT
  rw [cnfDecoder.decode_enc]
  exact ⟨fun a => decide (a ≠ 0),by simp [counterCNF]⟩

theorem counter_no (i : ℕ) : counter i ∉ twin := by
  change SAT.verifier (cnfDecoder.decode (encCNF (counterCNF i)),
    signs (cnfDecoder.decode (encCNF (counterCNF i)))) ≠ true
  rw [cnfDecoder.decode_enc]
  change false ≠ true
  decide

def patched (E : Set (List Bool)) := twin ∪ (E ∩ sat.language : Set (List Bool))

theorem patch_poly {E : Set (List Bool)} (hE : E.Finite) : patched E ∈ P encBits :=
  union_mem_P twin_poly (hE.subset Set.inter_subset_left).mem_P

theorem patch_sound (E : Set (List Bool)) : patched E ⊆ sat.language :=
  Set.union_subset (fun _ h => twin_sound h) Set.inter_subset_right

theorem patch_complete {E : Set (List Bool)} {x : List Bool}
    (h : Singletons (cnfDecoder.decode x) ∨ x ∈ E) :
    x ∈ patched E ↔ x ∈ sat.language :=
  ⟨fun hx => patch_sound E hx,fun hx => h.elim
    (fun h₁ => Or.inl ((agrees h₁).mpr hx)) (fun h₂ => Or.inr ⟨h₂,hx⟩)⟩

theorem patch_misses {E : Set (List Bool)} (hE : E.Finite) :
    ((sat.language : Set (List Bool)) \ patched E).Infinite := by
  intro h
  have hr : Set.range counter ⊆ E ∪ ((sat.language : Set (List Bool)) \ patched E) := by
    rintro _ ⟨i,rfl⟩
    by_cases hi : counter i ∈ E
    · exact Or.inl hi
    exact Or.inr ⟨counter_yes i,fun h => h.elim (counter_no i) (fun he => hi he.1)⟩
  exact Set.infinite_range_of_injective counter_inj ((hE.union h).subset hr)

theorem permanent {E : Set (List Bool)} (hE : E.Finite) :
    ∃ i, base i ⊆ sat.language ∧ ((sat.language : Set (List Bool)) \ base i).Infinite ∧
      (∀ x : List Bool, Singletons (cnfDecoder.decode x) ∨ x ∈ E →
        (x ∈ base i ↔ x ∈ sat.language)) ∧ (∀ d p, Table (base i) d p) := by
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive (patch_poly hE)
  refine ⟨i,?_⟩
  rw [hi]
  exact ⟨patch_sound _,patch_misses hE,fun _ h => patch_complete h,
    fun _ _ i j => (patch_complete (Or.inl (sample_singletons _ i j))).trans (sample_sat _ _ _)⟩

theorem survives {E : Set (List Bool)} (hE : E.Finite) :
    ∃ i, ((sat.language : Set (List Bool)) \ base i).Infinite ∧
      (∀ x : List Bool, Singletons (cnfDecoder.decode x) ∨ x ∈ E →
        (x ∈ base i ↔ x ∈ sat.language)) ∧
      (∀ (K : Type) [Field K] (m : ℕ), 203 ≤ m →
        2^((m-203)/16) ≤ (reject K (base i) m (m/2)).rank) ∧
      (∀ m b, Cheap (base i) m b → (m-219)^2 ≤ 32*b) := by
  obtain ⟨i,_,hi,ht,hu⟩ := permanent hE
  refine ⟨i,hi,ht,?_,?_⟩
  · intro K _ m hm
    obtain ⟨d,p,he,_,hd⟩ := exact_length hm
    unfold span at he
    refine le_trans (Nat.pow_le_pow_right (by decide) (show (m-203)/16 ≤ d by omega)) ?_
    exact (hu d p).rank K (show (11*p)/2 ≤ 11*p by omega) he.symm (by omega)
  rintro m b ⟨_,_,_,_,_,_,hM,hb⟩
  exact (hM.product (fun d p _ => hu d p)).trans (Nat.mul_le_mul_left _ hb)

end QGCT.Catalog.Split
