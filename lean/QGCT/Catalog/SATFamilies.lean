module

public import QGCT.Catalog.SATTag

/-!
# Arbitrary difficulty inside proper sublanguages passing every unit test

A word is included by a fixed verifier certificate or by the previous
finite patch. The extra certificate exposes a channel for an arbitrary
language A, with a fixed reduction independent of A. The sublanguage
is in P exactly when A is.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

namespace Tag

variable {r : ℕ} {A E : Set (List Bool)}

def family (r : ℕ) (E A : Set (List Bool)) :=
  patched E ∪ {x | guard x = true ∧ restore r x ∈ A}

theorem family_sound (r : ℕ) (E A : Set (List Bool)) : family r E A ⊆ sat.language :=
  Set.union_subset (patch_sound E) (fun _ h => guard_sound h.1)

theorem family_complete {x : List Bool} (h : Singletons (cnfDecoder.decode x) ∨ x ∈ E) :
    x ∈ family r E A ↔ x ∈ sat.language :=
  ⟨fun hx => family_sound _ _ _ hx,fun hx => Or.inl ((patch_complete h).mpr hx)⟩

theorem family_table (r : ℕ) (E A : Set (List Bool)) (d p : ℕ) :
    Table (family r E A) d p :=
  fun i j => (family_complete (Or.inl (sample_singletons _ i j))).trans (sample_sat _ _ _)

theorem family_misses (r : ℕ) (A : Set (List Bool)) (hE : E.Finite) :
    ((sat.language : Set (List Bool)) \ family r E A).Infinite := by
  intro h
  apply Set.infinite_range_of_injective counter_inj
  apply (hE.union h).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi : counter i ∈ E
  · exact Or.inl hi
  refine Or.inr ⟨counter_yes i,?_⟩
  rintro ((ht|hE')|⟨hg,_⟩)
  · exact counter_no _ ht
  · exact hi hE'.1
  simp [guard_counter] at hg

theorem family_poly (r : ℕ) (hE : E.Finite) (hA : A ∈ P encBits) :
    family r E A ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := hA
  refine union_mem_P (patch_poly hE)
    ⟨fun x => guard x && f (restore r x),?_,fun x => ?_⟩
  · have hg := guard_poly
    have hr := restore_poly r
    fun_prop
  simp [he]

theorem cover_length (hE : E.Finite) : ∃ r, ∀ x ∈ E, List.length x ≤ r := by
  exact ⟨hE.toFinset.sup List.length,fun x hx =>
    Finset.le_sup (f := List.length) (hE.mem_toFinset.mpr hx)⟩

theorem read_family (he : ∀ x ∈ E, List.length x ≤ r) (A : Set (List Bool)) :
    embed r ⁻¹' family r E A = A := by
  ext w
  change embed r w ∈ family r E A ↔ w ∈ A
  have hx : embed r w ∉ E := fun h => (embed_long r w).not_ge (he _ h)
  simp [family,patched,guard_embedded,embedded_missed]
  exact fun h => (hx h.1).elim

theorem family_iff (hE : E.Finite) (he : ∀ x ∈ E, List.length x ≤ r)
    (A : Set (List Bool)) :
    family r E A ∈ P encBits ↔ A ∈ P encBits := by
  refine ⟨?_,family_poly _ hE⟩
  rintro ⟨f,hf,h⟩
  refine ⟨_,hf.comp (embed_poly r),fun x => ?_⟩
  exact (Set.ext_iff.mp (read_family he A) x).symm.trans (h _)

end Tag

end QGCT.Catalog.Split
