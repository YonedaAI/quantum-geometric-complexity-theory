module

public import QGCT.Prefix.Complete

/-!
# The first successful machine budget and its range
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

/-- Least prefix of the clocked machine enumeration passing all tests through m. -/
def cutoff := Nat.find (memorized D m)

theorem at_cutoff : Fits D (cutoff D m) m :=
  Nat.find_spec (memorized D m)

theorem cutoff_le : cutoff D m ≤ c ↔ Fits D c m :=
  ⟨fun h => more D c m h (at_cutoff D m), Nat.find_min' (memorized D m)⟩

theorem cutoff_pos : 0 < cutoff D m := by
  obtain ⟨i,_⟩ := at_cutoff D m
  exact (Nat.zero_le _).trans_lt i.isLt

theorem cutoff_mono : Monotone (cutoff D) :=
  fun _ b h => (cutoff_le D _ _).mpr (fewer D _ b (at_cutoff D b) h)

theorem cutoff_bounded : BddAbove (Set.range (cutoff D)) ↔ D.language ∈ P encBits := by
  rw [polynomial]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun n => (cutoff_le D a n).mp (ha (Set.mem_range_self n))⟩
  rintro ⟨a,ha⟩
  refine ⟨a,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (cutoff_le D a n).mpr (ha n)

theorem infinite : (Set.range (cutoff D)).Infinite ↔ D.language ∉ P encBits := by
  rw [← cutoff_bounded,Set.Infinite,Set.finite_iff_bddAbove]

/-- Distinct nonzero columns of the table with rows 0 to c and columns 0 to m. -/
def seen := (((range (m+1)).image (cutoff D)).filter fun i => i ≤ c)

theorem mem_seen {a : ℕ} :
    a ∈ seen D c m ↔ (∃ j ≤ m, cutoff D j = a) ∧ a ≤ c := by
  simp only [seen,mem_filter,mem_image,mem_range,Nat.lt_succ_iff]

theorem seen_all (s : Finset ℕ) (hs : (s : Set ℕ) ⊆ Set.range (cutoff D)) :
    ∃ n, ∀ u ≥ n, s ⊆ seen D u u := by
  have h : ∀ a ∈ s, ∃ j, cutoff D j = a := fun _ ha => hs ha
  choose! f hf using h
  refine ⟨s.sup (fun a => max (f a) a), fun u hu a ha => ?_⟩
  have hm := (le_sup (f:=fun a => max (f a) a) ha).trans hu
  exact (mem_seen D u u).mpr ⟨⟨f a,(max_le_iff.mp hm).1,hf a ha⟩,(max_le_iff.mp hm).2⟩

theorem unbounded_counts : Filter.Tendsto (fun i => (seen D i i).card) Filter.atTop Filter.atTop ↔
    D.language ∉ P encBits := by
  rw [← infinite, Filter.tendsto_atTop]
  constructor
  · intro h hs
    obtain ⟨i,hi⟩ := (h (hs.toFinset.card+1)).exists
    have hh : seen D i i ⊆ hs.toFinset := by
      intro a ha
      obtain ⟨⟨j,_,hj⟩,_⟩ := (mem_seen D i i).mp ha
      exact hs.mem_toFinset.mpr ⟨j,hj⟩
    exact (Nat.not_succ_le_self _) (hi.trans (card_le_card hh))
  intro h b
  obtain ⟨s,hs,rfl⟩ := h.exists_subset_card_eq b
  obtain ⟨i,hi⟩ := seen_all D s hs
  exact (Filter.eventually_atTop.mpr ⟨i,fun j hj => card_le_card (hi j hj)⟩)
end QGCT.Prefix
