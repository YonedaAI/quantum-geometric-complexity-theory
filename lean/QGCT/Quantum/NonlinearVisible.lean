module

public import QGCT.Quantum.NonlinearDouble

/-!
# Counting the independent affine coordinates forced by a common record
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical


variable {S F R' : Finset ((I → Bool) → Bool)}

variable [Fintype I] {K : Type} {θ : (I → Bool) → K} {h d : ℕ}

def cell (θ : (I → Bool) → K) (t : K) := univ.filter fun x => θ x = t

@[simp] lemma cell_iff {t : K} : x ∈ cell θ t ↔ θ x = t := by simp [cell]

def fixed (θ : (I → Bool) → K) (S : Finset ((I → Bool) → Bool)) (t : K) :=
  S.filter (Stable (cell θ t))

def visible (θ : (I → Bool) → K) (Q : (I → Bool) → Bool) :=
  univ.filter fun x => Stable (cell θ (θ x)) Q

def activity (θ : (I → Bool) → K) (S : Finset ((I → Bool) → Bool)) :=
  ∑ x, (fixed θ S (θ x)).card

lemma activity_eq (θ : (I → Bool) → K) (S : Finset ((I → Bool) → Bool)) :
    activity θ S = ∑ Q ∈ S, (visible θ Q).card := by
  simp only [activity,fixed,visible,card_filter]
  exact sum_comm

lemma visible_of_frozen (hf : Frozen P b Q) (hp : ∀ x y, θ x = θ y → P x = P y) :
    fiber P b ⊆ visible θ Q := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro u hu v hv
  exact hf u v ((hp _ _ (cell_iff.mp hu)).trans (fiber_iff.mp hx))
    ((hp _ _ (cell_iff.mp hv)).trans (fiber_iff.mp hx))

lemma activity_lower (h : ∀ Q ∈ S, volume I ≤ 4*(visible θ Q).card) :
    S.card*volume I ≤ 4*activity θ S := by
  rw [activity_eq,mul_sum]
  have hu := sum_le_sum h
  rwa [sum_const,smul_eq_mul] at hu

lemma fixed_packing (hs : Independent S) (θ : (I → Bool) → K) (t : K) :
    2^(fixed θ S t).card*(cell θ t).card ≤ volume I :=
  (hs.subset (filter_subset _ _)).packing (fun _ e => (mem_filter.mp e).2)


end QGCT.Quantum.Nonlinear
