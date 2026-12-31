module

public import QGCT.Deletion.Votes

/-!
# One common word forces many errors in disjoint address classes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {F : Set Word}

theorem wrong_long (h : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (N : ℕ) :
    ∃ x : Word, N ≤ x.length ∧ ¬Right F x := by
  by_contra! hn
  let s := List.replicate N false
  have he : withPrefix s F = sat.language := by
    ext x
    have hl := sector_length (marked s x)
    rw [show s.length = N by simp [s]] at hl
    exact (hn _ hl).trans (padded s x)
  apply uniform_sat.mp h
  exact he ▸ prefix_time s hp

def support (f : Word → Bool) (x : Word) (n : ℕ) :=
  (Finset.range (2*n+1)).filter fun j => f (block j ++ x) = true

theorem count_eq (f : Word → Bool) (x : Word) (n : ℕ) :
    count f x n = (support f x n).card := by
  let p (j : ℕ) := f (block j ++ x)
  have hh : ((List.range (2*n+1)).filter p).toFinset = support f x n := by
    ext j
    simp [support,p]
  rw [count,List.countP_eq_length_filter,←hh,
    List.toFinset_card_of_nodup (List.nodup_range.filter _)]

theorem many_wrong (h : YonedaAI.UniformGoal) (hp : F ∈ P encBits) (d N : ℕ) :
    ∃ (x : Word) (T : Finset ℕ), N ≤ x.length ∧ (x.length+1)^d < T.card ∧
    ∀ j ∈ T, j < 2*(x.length+1)^d+1 ∧ ¬Right F (block j ++ x) := by
  obtain ⟨f,hf,he⟩ := mem_P.mp hp
  let B := {x | vote d f x = true}
  have hb : B ∈ P encBits := mem_P.mpr ⟨_,vote_time d hf,fun _ => Iff.rfl⟩
  obtain ⟨x,hx,hh⟩ := wrong_long h hb N
  let n := (x.length+1)^d
  have hv : x ∈ B ↔ n < (support f x n).card := by
    change decide (n < count f x n) = true ↔ _
    rw [decide_eq_true_eq,count_eq]
  by_cases ht : x ∈ sat.language
  · have hn : (support f x n).card ≤ n := le_of_not_gt (fun hu => hh (iff_of_true (hv.mpr hu) ht))
    let T := (Finset.range (2*n+1)).filter (fun j => ¬ f (block j ++ x) = true)
    have ha : (support f x n).card + T.card = 2*n+1 :=
      (card_filter_add_card_filter_not (s:=range (2*n+1)) (fun j => f (block j ++ x) = true)).trans (card_range _)
    refine ⟨x,T,hx,show n < T.card by omega,fun j hj => ?_⟩
    obtain ⟨hj,hk⟩ := mem_filter.mp hj
    refine ⟨mem_range.mp hj,fun hr => hk ?_⟩
    exact (he _).mp (hr.mpr ((block_mem j x).mpr ht))
  have hn : n < (support f x n).card := hv.mp (by
    by_contra hu
    exact hh (iff_of_false hu ht))
  refine ⟨x,support f x n,hx,hn,fun j hj => ?_⟩
  obtain ⟨hj,hk⟩ := mem_filter.mp hj
  exact ⟨mem_range.mp hj,fun hr => ht ((block_mem _ _).mp (hr.mp ((he _).mpr hk)))⟩
end QGCT.Deletion
