module

public import QGCT.Cycles.Counter

/-!
# Two stages per set compute a threshold on the missed sets
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Coverage

def counter (k : ℕ) (A : List (Set α)) : Network α (Track k) :=
  A.flatMap fun a => [horizontal k a,turn k]

def misses (A : List (Set α)) (S : Set α) := A.countP (fun a => decide (Disjoint a S))

def hits (A : List (Set α)) (S : Set α) := A.countP (fun a => decide (¬Disjoint a S))

theorem total (A : List (Set α)) (S : Set α) : misses A S + hits A S = A.length := by
  unfold misses hits
  induction A with
  | nil => rfl
  | cons a A ih =>
    by_cases h : Disjoint a S
    · simp [h] at ih ⊢;omega
    simp [h] at ih ⊢;omega

@[simp] theorem misses_empty (A : List (Set α)) : misses A ∅=A.length := by
  rw [misses,List.countP_eq_length]
  simp

@[simp] theorem hits_empty (A : List (Set α)) : hits A ∅ = 0 := by
  have hh := total A ∅
  rw [misses_empty] at hh
  omega

theorem misses_append (A : List (Set α)) (a S : Set α) :
    misses (A++[a]) S = misses A S + missed a S := by simp [misses,missed]

theorem counter_append (k : ℕ) (A : List (Set α)) (a : Set α) :
    counter k (A++[a]) = counter k A ++ [horizontal k a,turn k] := by simp [counter]

@[simp] theorem counter_length (k : ℕ) (A : List (Set α)) :
    (counter k A).length=2*A.length := by
  induction A using List.reverseRecOn with
  | nil => rfl
  | append_singleton A a ih => rw [counter_append];simp [ih];omega

theorem upper (k : ℕ) (S : Set α) (A : List (Set α)) {x : Track k}
    (hx : x∈reach S (counter k A) {atLevel k 0}) : level x ≤ misses A S := by
  induction A using List.reverseRecOn generalizing x with
  | nil =>
    have he : x=atLevel k 0 := hx
    simp [he,atLevel,level]
  | append_singleton A a ih =>
    rw [counter_append,reach_append] at hx
    obtain ⟨y,⟨z,hz,hy⟩,he⟩ := hx
    rw [misses_append,← turn_preserves he]
    exact (horizontal_bound hy).trans (Nat.add_le_add_right (ih hz) _)

theorem attainable (k : ℕ) (S : Set α) (A : List (Set α)) :
    atLevel k (misses A S)∈reach S (counter k A) {atLevel k 0} := by
  induction A using List.reverseRecOn with
  | nil => rfl
  | append_singleton A a ih =>
    rw [counter_append,reach_append,misses_append]
    obtain ⟨y,⟨z,hz,hy⟩,he⟩ := advance_one k (misses A S) a S
    have ht : z=atLevel k (misses A S) := hz
    subst z
    exact ⟨y,⟨_,ih,hy⟩,he⟩

theorem path_iff (k : ℕ) (S : Set α) (A : List (Set α)) :
    atLevel k k∈reach S (counter k A) {atLevel k 0} ↔ k≤misses A S := by
  constructor
  · intro h
    simpa [atLevel,level] using upper k S A h
  intro h
  simpa [atLevel,Nat.min_eq_left h] using attainable k S A


end Coverage

end Switching

end QGCT.Cycles
