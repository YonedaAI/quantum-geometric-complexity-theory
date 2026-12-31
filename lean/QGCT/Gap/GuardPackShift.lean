module

public import QGCT.Gap.GuardDropPrice

/-!
# Exact comparison overhead with every reserve and price budget

Replacing a designated list by fresh comparison pairs
without extra seven-bit terms preserves every batch
saving, including all savings with a prescribed number
of auxiliary pools. Price thresholds move by the same
integer offset at the original budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}


open Slices.Cut (Shift)

theorem compare_build (g : Wire r) (U : Pool r) :
    Build (copies (insert g U)) (insert (low g) (sides g U)) 2 := by
  let S := copies (insert g U)
  have hg : g ∘ Fin.tail ∈ S := ⟨g,Set.mem_insert _ _,rfl⟩
  have hx : address r ∈ inputs (r+1) := ⟨0,rfl⟩
  have hh : Build S (insert (high g) S) 1 := build_or (Or.inr hx) (Or.inl hg)
  have hl : Build (insert (high g) S) (insert (low g) (insert (high g) S)) 1 :=
    build_and (Or.inr hx) (Or.inl (Set.mem_insert_of_mem _ hg))
  refine (hh.thenBuild hl).keep (Set.insert_subset (Set.mem_insert _ _) ?_)
  apply Set.Subset.trans _ (Set.subset_insert _ _)
  refine Set.insert_subset (Set.mem_insert _ _) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact Set.mem_insert_of_mem _ ⟨w,Set.mem_insert_of_mem _ hw,rfl⟩

theorem compare_shift (hg : ¬Static g) (U : Pool r) :
    Shift (insert g U) (insert (low g) (sides g U)) 2 := by
  obtain ⟨a,ha⟩ := nonstatic_values hg false
  exact Drop.shift (Xor.pin_minor false) (pin_agree a) (compare_kept hg U)
    (compare_credits hg ha U) Fin.tail (free_tail r) (compare_build g U)

namespace Pack

variable {L : List (Wire r × ℕ)}

theorem shift (h : Valid L) (hz : total L = 0) (U : Pool r) :
    Shift (demand L U) (outputs L U) (2*L.length) := by
  induction L generalizing U with
  | nil => exact Shift.refl U
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    rw [total_cons] at hz
    have hm : m = 0 := by omega
    subst m
    have hh := ih h.tail (show total L = 0 by omega) (insert g U)
    rw [outputs_insert] at hh
    rw [List.length_cons,Nat.mul_succ]
    exact hh.trans (compare_shift (lifted h.head L) _)

theorem exact_transfer (h : Valid L) (hz : total L = 0) :
    let U : Pool r := {g | ∃ m, (g,m) ∈ L}
    let V := outputs L ∅
    V.ncard = 2*L.length ∧ (∀ w, w ∘ baseRow L ∉ V) ∧ Shift U V (2*L.length) := by
  have hd := demand_eq L ∅
  rw [Set.union_empty] at hd
  dsimp only
  rw [← hd]
  exact ⟨(complete h).1,(complete h).2.1,shift h hz _⟩

end Pack

end QGCT.Gap.PairTests.Isolation.Guard
