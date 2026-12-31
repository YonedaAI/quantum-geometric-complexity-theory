module

public import QGCT.Gap.SupportLive

/-!
# Trimming inessential coordinates of a simultaneous output problem

Keep every coordinate used by a non-input output, with at least two
positions in the smaller alphabet. The forward map uses projections
only. The reverse map needs at most one shared constant, including
when the original input arity is zero.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Support

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Balance Voting Lift

variable {n : ℕ} {S : Pool n} {f : BooleanFunction n}

theorem agree {x y : BitString n} (h : ∀ i, Uses f i → x i = y i) : f x = f y := by
  have aux (s : Finset (Fin n)) (x : BitString n)
      (hu : ∀ i, Uses f i → x i = y i) (hs : ∀ i ∉ s, x i = y i) : f x = f y := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have he : x = y := funext fun i => hs i (by simp)
      rw [he]
    | @insert i s hi ih =>
      let z := Function.update x i (y i)
      have he : f x = f z := by
        by_cases hh : y i = x i
        · simp [z,hh]
        by_contra hf
        have hw : Uses f i := ⟨x,by simpa [z,Bool.eq_not_of_ne hh] using Ne.symm hf⟩
        exact hh (hu i hw).symm
      rw [he]
      apply ih
      · intro j hj
        by_cases hj' : j = i
        · subst j; simp [z]
        simpa [z,Function.update_of_ne hj'] using hu j hj
      intro j hj
      by_cases hj' : j = i
      · subst j; simp [z]
      simpa [z,Function.update_of_ne hj'] using hs j (by simp [hj,hj'])
  exact aux univ x h (by simp)

def index (S : Pool n) (i : Fin n) : Fin (arity S) :=
  if hi : i ∈ live S then
    Fin.castLE (le_max_right _ _) ((live S).equivFin ⟨i,hi⟩)
  else ⟨0,lt_of_lt_of_le (by decide) (arity_pos S)⟩

def shrink (S : Pool n) (x : BitString (arity S)) : BitString n := fun i => x (index S i)

def gather (S : Pool n) (x : BitString n) : BitString (arity S) :=
  fun j => if hj : j.val < (live S).card then x ((live S).equivFin.symm ⟨j.val,hj⟩).val
    else true

def trim (S : Pool n) : Pool (arity S) := (fun g => g ∘ shrink S) '' S

theorem recover (hf : f ∈ paid S) : (f ∘ shrink S) ∘ gather S = f := by
  funext x
  change f (shrink S (gather S x)) = f x
  apply agree
  intro i hi
  have hl : i ∈ live S := mem_live.mpr ⟨f,hf,hi⟩
  simp [shrink,index,hl,gather,Fin.castLE]

theorem gather_cost (S : Pool n) : poolCost (coordinates (gather S)) ≤ 1 := by
  have hs : coordinates (gather S) ⊆ {fun _ => true} ∪ inputs n := by
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val < (live S).card
    · exact Or.inr ⟨((live S).equivFin.symm ⟨i.val,hi⟩).val,funext fun x => by simp [gather,hi]⟩
    exact Or.inl (Set.mem_singleton_iff.mpr (funext fun x => by simp [gather,hi]))
  have hu := synthesis_cost (Synthesis.const (s := inputs n) true)
  rw [cost_free,zero_add] at hu
  exact (cost_mono hs).trans hu

theorem trim_upper (S : Pool n) (N : ℕ) : batchCost (trim S) N ≤ batchCost S N := by
  have hu := batch_substitution (shrink S) S N
  have hs : coordinates (shrink S) ⊆ inputs (arity S) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨index S i,rfl⟩
  rw [batch_inputs hs,zero_add] at hu
  exact hu

theorem trim_lower (S : Pool n) (N : ℕ) : batchCost S N ≤ batchCost (trim S) N + N := by
  have hs : S ⊆ inputs n ∪ (fun g => g ∘ gather S) '' trim S := by
    intro f hf
    by_cases hi : f ∈ inputs n
    · exact Or.inl hi
    exact Or.inr ⟨_,⟨f,hf,rfl⟩,recover ((mem_paid _ _).mpr ⟨hf,hi⟩)⟩
  apply ((batch_relative hs N).trans (batch_substitution _ _ _)).trans
  rw [add_comm (batchCost _ N)]
  exact Nat.add_le_add_left ((batchCost_upper _ _).trans
    ((Nat.mul_le_mul_left _ (gather_cost S)).trans (by rw [mul_one]))) _

end QGCT.Gap.Slices.Support
