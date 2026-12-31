module

public import QGCT.Catalog.CrossDual

/-!
# Two disjoint universal bases after removing inputs

When three input positions are available, take the masked base in
one direction and the dual of the one in the opposite direction.
Every potential common noninput wire would force a truth-table entry
to have both values.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Cross

variable {i j l : Fin m} {f : BooleanFunction m} {b c : Bool}

theorem mirror (f : BooleanFunction m) (x : BitString m) :
    dual f (fun a => !x a) = !f x := by simp [dual]

theorem side_cross (hij : i ≠ j) (hf : f ∈ side i b) (hg : dual f ∈ side j c) : False := by
  let x : BitString m := fun u => if u = i then !b else c
  have h₀ : f x = false := by
    cases he : f x with
    | false => rfl
    | true => have := hf x he; simp [x] at this
  have h₁ := hg (fun a => !x a) (by rw [mirror,h₀]; rfl)
  simp [x,hij.symm] at h₁

theorem side_extra (hf : f ∈ side i b) (hg : dual f ∈ extra j i) : False := by
  obtain ⟨x,hx,hy⟩ := hg.2 b
  have ht : f (fun a => !x a) = true := by simpa [dual] using hy
  have hh := hf _ ht
  simp [hx] at hh

theorem extra_cross (hij : i ≠ j) (hf : f ∈ extra i j) (hg : dual f ∈ extra j i) : False := by
  obtain ⟨b,hb⟩ := hf.1
  obtain ⟨c,hc⟩ := hg.1
  let x : BitString m := fun u => if u = i then b else !c
  have h₀ := hb x (by simp [x])
  have h₁ := hc (fun a => !x a) (by simp [x,hij.symm])
  simp [mirror,h₀] at h₁

theorem apart (hij : i ≠ j) : base i j ∩ dualPool (base j i) = inputs m := by
  have h₀ (u v : Fin m) : inputs m ⊆ base u v := fun _ h => Or.inl (Or.inl h)
  apply Set.Subset.antisymm _ (Set.subset_inter (h₀ _ _) (dual_input (h₀ _ _)))
  rintro f ⟨hf,hg⟩
  change dual f ∈ base j i at hg
  have ht : dual f ∈ inputs m → f ∈ inputs m :=
    fun h => (dual_in f (inputs m)).mp (dual_input Set.Subset.rfl h)
  rcases hf with (hf|hf|hf)|hf
  · exact hf
  · rcases hg with (hg|hg|hg)|hg
    · exact ht hg
    · exact (side_cross hij hf hg).elim
    · exact (side_cross hij hf hg).elim
    exact (side_extra hf hg).elim
  · rcases hg with (hg|hg|hg)|hg
    · exact ht hg
    · exact (side_cross hij hf hg).elim
    · exact (side_cross hij hf hg).elim
    exact (side_extra hf hg).elim
  rcases hg with (hg|hg|hg)|hg
  · exact ht hg
  · exact (side_extra hg (by rwa [dual_dual])).elim
  · exact (side_extra hg (by rwa [dual_dual])).elim
  exact (extra_cross hij hf hg).elim

/-- Every pool containing either base is itself available in a
single shared DAG. No noninput function belongs to both bases. -/
theorem independent (hm : 3 ≤ m) :
    ∃ A B : Pool m, FullInterval A ∧ FullInterval B ∧ A ∩ B = inputs m := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let l : Fin m := ⟨2,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hil : i ≠ l := by simp [i,l]
  have hjl : j ≠ l := by simp [j,l]
  exact ⟨_,_,full hij hil hjl,dual_full (full hij.symm hjl hil),apart hij⟩

end Cross

end QGCT.Catalog
