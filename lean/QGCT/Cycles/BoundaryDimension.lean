module

public import QGCT.Cycles.BoundaryRigidity
public import QGCT.Cycles.SignedThreshold

/-!
# Exact small table presentations and the first dimension gap

Fix a set T distinguishing the two tables with the smallest possible
cardinality. Below three halves of the lower bound, the whole
predicate must say that all of a collection of disjoint groups are hit.
Conversely any such collection achieves the bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

variable {M : Set α → Prop} {n : ℕ}

def FirstMark (M : Set α → Prop) (T : Finset α) :=
  M T ∧ ∀ U : Finset α, U.card<T.card → ¬M U

def Grouped (M : Set α → Prop) (T : Finset α) :=
  ∃ p : α → Option α, (∀ i∈T,p i=some i) ∧
    (∀ i j, p i=some j → j∈T) ∧ M=Hits T p

omit [Fintype α] [DecidableEq α] in
theorem FirstMark.coefficients (ht : FirstMark M T) (hg : Generates c M) : First c T := by
  have h : MinOrder c T.card := by
    intro U hu
    by_contra h
    exact ht.2 U hu ((hg U).mpr ⟨U,Set.Subset.rfl,h⟩)
  obtain ⟨U,hu,hn⟩ := (hg T).mp ht.1
  have he : U=T := eq_of_subset_of_card_le hu (le_of_not_gt (fun hl => hn (h U hl)))
  exact ⟨he ▸ hn,h⟩

omit [DecidableEq α] in
theorem Grouped.presents (h : Grouped M T) (ht : T.Nonempty)
    (hn : 2^(T.card-1) ≤ n) : Presents M n := by
  classical
  obtain ⟨p,_,_,rfl⟩ := h
  let F := ({T.image some} : Finset (Finset (Option α)))
  have hf : ∅∉F := by simp [F,ht]
  have hc : ∑ U∈F, 2^(U.card-1) ≤ n := by
    simpa only [F,sum_singleton,card_image_of_injective _ (Option.some_injective α)] using hn
  have hp := (generated_price F hf hc).restrict p
  have he : (fun S => generated F (p '' S))=Hits T p := by
    funext S
    simp [generated,F,Hits,Set.image_subset_iff]
    rfl
  rwa [he] at hp

omit [Fintype α] [DecidableEq α] in
theorem FirstMark.lower (ht : FirstMark M T) (hp : Presents M n) :
    2^(T.card-1)≤n := by
  obtain ⟨f,g,rfl⟩ := hp
  simpa using minimal_bound f g ht.1 (fun U hu => ht.2 U (card_lt_card hu))

omit [DecidableEq α] in
theorem FirstMark.grouped (ht : FirstMark M T) (hp : Presents M n)
    (hn : 4*n<3*2^T.card) : Grouped M T := by
  classical
  obtain ⟨c,_,hg,hc⟩ := presents_iff.mp hp
  have hs : Thin c T := by
    rw [Thin,cost_all]
    have hh : (4:ℤ)*n<3*2^T.card := by exact_mod_cast hn
    omega
  exact (ht.coefficients hg).groups hs hg

omit [DecidableEq α] in
theorem FirstMark.small_iff (ht : FirstMark M T) (h₀ : ¬ M ∅)
    (hn : 4*n<3*2^T.card) :
    Presents M n ↔ 2^(T.card-1)≤n ∧ Grouped M T := by
  have hT : T.Nonempty := ne_empty_iff_nonempty.mp (by
    rintro rfl
    exact h₀ (by simpa using ht.1))
  exact ⟨fun h => ⟨ht.lower h,ht.grouped h hn⟩,fun h => h.2.presents hT h.1⟩

omit [DecidableEq α] in
theorem FirstMark.minimum_iff (ht : FirstMark M T) (h₀ : ¬ M ∅) :
    Presents M (2^(T.card-1)) ↔ Grouped M T := by
  have hp : 0<T.card := card_pos.mpr (ne_empty_iff_nonempty.mp (by
    rintro rfl
    exact h₀ (by simpa using ht.1)))
  have hn : 4*2^(T.card-1)<3*2^T.card := by
    have hpow : 2^T.card=2^(T.card-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hp]
    rw [hpow]
    have h' : 0<2^(T.card-1) := by positivity
    omega
  simpa only [le_refl,true_and] using ht.small_iff h₀ hn

end Boundary

end Signed

end Switching

end QGCT.Cycles
