module

public import QGCT.Masking.QueryJointFree

/-!
# Arbitrary finite families of independently scaled tests

A family of independent tests is assigned the union of the usable
orders of its members. This allows the contributing member to vary
with the input width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Joint

open Magnitude (Tests Signed Enough)
open Mixed (Schedule Band pair)

variable {M N T : Tests} {U V : ℕ → Set ℕ} {A : ℕ → ℕ → Set ℕ}
    {j d n c : ℕ} {a b : ℝ}


theorem vacuous : Criterion (fun _ => ∅) (fun _ _ _ => True) := by
  refine ⟨?_,2,by norm_num,fun _ => 0,by fun_prop,Eventually.of_forall fun _ _ _ _ _ => trivial⟩
  apply (Transfers.finite (j := 0) (A := fun _ _ => ∅) (M := fun _ _ _ => True)
    (fun _ hp hl => (hp.not_ge hl).elim)).mono
  exact fun _ => Set.empty_subset _

variable {I : Type*} {O : I → ℕ → Set ℕ} {F : I → Tests}

def pooled (O : I → ℕ → Set ℕ) (s : Set I) (n : ℕ) := {d | ∃ i ∈ s, d ∈ O i n}

def allTests (F : I → Tests) (s : Set I) : Tests := fun n f g => ∀ i ∈ s, F i n f g

theorem Criterion.on_set (h : ∀ i, Criterion (O i) (F i)) (s : Set I) (hs : s.Finite) :
    Criterion (pooled O s) (allTests F s) := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    have hO : pooled O ∅ = fun _ => ∅ := by ext; simp [pooled]
    have hF : allTests F ∅ = fun _ _ _ => True := by funext; simp [allTests]
    rw [hO,hF]
    exact vacuous
  | @insert i s _ _ ih =>
    have hO : pooled O (insert i s) = union (O i) (pooled O s) := by
      ext n d
      simp [pooled,union,or_and_right,exists_or]
    have hF : allTests F (insert i s) = pair (F i) (allTests F s) := by
      funext n f g
      simp [allTests,pair]
    rw [hO,hF]
    exact (h i).combine ih

theorem Criterion.family [Finite I] (h : ∀ i, Criterion (O i) (F i)) :
    Criterion (fun n => {d | ∃ i, d ∈ O i n}) (fun n f g => ∀ i, F i n f g) := by
  have hO : pooled O Set.univ = fun n => {d | ∃ i, d ∈ O i n} := by ext; simp [pooled]
  have hF : allTests F Set.univ = fun n f g => ∀ i, F i n f g := by funext; simp [allTests]
  rw [← hO,← hF]
  exact Criterion.on_set h _ Set.finite_univ

end Coherent.Joint

end QGCT.Masking
