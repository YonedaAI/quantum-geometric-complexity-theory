module

public import QGCT.Refinement.Price
public import QGCT.Coverage.Pool

/-!
# Pools of marked signals and their unit-weight agreement tests
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open Cslib QGCT.Transport QGCT.Coverage
variable {m n j : ℕ} (e : Fin j ≃ BooleanFunction m)
  (L R : BooleanFunction m → BooleanFunction n)

def tags (S : Pool m) (x : BitString n) : BitString j :=
  fun k => if e k ∈ S then L (e k) x else false

def trim (S : Pool m) (b : BitString j) : BitString j :=
  fun k => if e k ∈ S then b k else false

def bitWeight (f : BooleanFunction m) (b : BitString j) : ℤ :=
  if b (e.symm f) then 1 else 0

def ParallelTables := ∃ σ : Equiv.Perm (BitString n), ∀ f x, L f x = R f (σ x)

theorem counts_tags (h : ParallelTables L R) (S : Pool m) :
    Counts (tags e L S) (tags e R S) := by
  obtain ⟨σ,hσ⟩ := h
  refine counts_iff.mpr ⟨σ,?_⟩
  intro x
  funext k
  simp only [tags, hσ]

theorem trim_insert (S : Pool m) (f : BooleanFunction m) :
    trim e S ∘ tags e L (insert f S) = tags e L S := by
  funext x k
  by_cases hk : e k ∈ S <;> simp [trim,tags,hk]

theorem split_tags (S : Pool m) (f : BooleanFunction m) :
    BitSplit (trim e S) (bitWeight e f) (tags e L (insert f S)) (tags e R (insert f S)) := by
  constructor
  · intro i
    unfold bitWeight
    split <;> split <;> norm_num
  · intro i ht hw
    funext k
    by_cases hk : e k ∈ S
    · simpa only [trim,ite_eq_left hk] using congrFun ht k
    by_cases hf : e k = f
    · subst f
      simp only [bitWeight, Equiv.symm_apply_apply] at hw
      generalize tags e L (insert (e k) S) i k = a at *
      generalize tags e R (insert (e k) S) i k = b at *
      cases a <;> cases b <;> simp_all
    · simp [tags,hf,hk]

def tests {T : Type*} (x : T → BitString n) : Pool m :=
  {f | ∀ i, L f (x i) = R f (x i)}

theorem tests_iff {T : Type*} (x : T → BitString n) (S : Pool m) :
    liftLabels T (tags e L S) x = liftLabels T (tags e R S) x ↔ S ⊆ tests L R x := by
  constructor
  · intro h f hf i
    have he := congrFun (congrFun h i) (e.symm f)
    simpa [liftLabels,tags,hf] using he
  · intro h
    funext i k
    by_cases hk : e k ∈ S
    · simpa [liftLabels,tags,hk] using h hk i
    · simp [liftLabels,tags,hk]
end QGCT.Refinement
