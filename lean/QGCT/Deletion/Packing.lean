module

public import QGCT.Deletion.Padding

/-!
# Prescribing an arbitrary address for a local contradiction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

open Uniform.Search
variable {s : Word} {F : Set Word} {m i : ℕ}

theorem in_region {x : Word} {a : List ℕ} (h : ∀ y ∈ region a, y.length ≤ m → ¬Detects F y)
    (hx : x ∈ region a) (hm : x.length ≤ m) : Right F x := by
  have hl := not_not.mp (mt detects.mpr (h x hx hm))
  by_cases ht : Thin x
  · exact (hl.1 ht).trans ht.correct.symm
  obtain ⟨y,z,hs⟩ := split_exists ht
  obtain ⟨hy,hz⟩ := hs.region hx
  have hu := in_region h hy (hs.1.length.le.trans hm)
  have hv := in_region h hz (hs.2.1.length.le.trans hm)
  exact (hl.2 y z hs).trans ((or_congr hu hv).trans hs.correct.symm)
termination_by x.length
decreasing_by
  · exact hs.1.length
  exact hs.2.1.length

def At (s : Word) (i m : ℕ) := ∃ x ∈ sector s, x.length ≤ m ∧ Detects (base i) x

theorem amplify (s : Word) (i : ℕ) :
    ∃ j, ∀ m, Hit j m → At s i (m + 37*s.length) := by
  obtain ⟨j,hj⟩ := prefix_index i s
  refine ⟨j,fun m hm => ?_⟩
  by_contra hn
  unfold At at hn
  push Not at hn
  apply (hit_iff j m).mp hm
  intro x hx
  have hp : (header s ++ x).length ≤ m + 37*s.length := by
    rw [List.length_append]
    have := overhead s
    omega
  have he := in_region hn (marked s x) hp
  rw [hj]
  exact Iff.trans he (padded s x)

theorem addressed :
    YonedaAI.UniformGoal ↔ ∀ i s, ∃ m, At s i m := by
  rw [per_index]
  constructor
  · intro h i s
    obtain ⟨j,hj⟩ := amplify s i
    obtain ⟨x,hx⟩ := h j
    exact ⟨_,hj x.length ⟨x,le_rfl,hx⟩⟩
  intro h i
  obtain ⟨_,x,_,_,hx⟩ := h i []
  exact ⟨x,hx⟩

theorem At.mono {n : ℕ} (h : At s i m) (hm : m ≤ n) : At s i n := by
  obtain ⟨x,hx,hy,hf⟩ := h
  exact ⟨x,hx,hy.trans hm,hf⟩

theorem disjoint {s t : Word} (he : s.length = t.length) (hne : s ≠ t) :
    Disjoint (sector s) (sector t) :=
  Set.disjoint_left.mpr fun _ hs ht => hne (sector_unique hs ht he)
end QGCT.Deletion
