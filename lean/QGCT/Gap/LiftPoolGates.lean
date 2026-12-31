module

public import QGCT.Gap.LiftPost

/-!
# Sharing all weighted comparisons across many outputs

At exact balance accept according to the appropriate selector vote.
Strict and weak weighted threshold tests suffice for the whole
pool. Each function then needs at most eleven additional gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting

variable {n k r : ℕ} {S : Pool n} {a b d t : BooleanFunction n}

theorem Post.switch (hd : d ∈ S) (ht : t ∈ S) : Post S (fun z => d z ^^ (!(t z))) 5 := by
  have he : (fun z => d z ^^ (!(t z))) = (fun z => !((d z || t z) && !(d z && t z))) := by
    funext z
    cases d z <;> cases t z <;> rfl
  rw [he]
  exact (((wire hd).or (wire ht)).and ((wire hd).and (wire ht)).neg).neg

theorem Post.vote (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (ht : t ∈ S) :
    Post S (fun z => med (a z) (b z) (d z ^^ (!(t z)))) 9 := by
  have he (x y z : Bool) : med x y z = ((x && y) || ((x || y) && z)) := by decide +revert
  simp only [he]
  exact ((wire ha).and (wire hb)).or (((wire ha).or (wire hb)).and (switch hd ht))

def test (k r j : ℕ) : BooleanFunction (k+(r+3)) := fun z => decide (j ≤ score z)

theorem test_cost (hr : k+4 ≤ 2^r) (j : ℕ) : poolCost {test k r j} ≤ 18*halfway r := by
  let v := scoreVotes (k := k) (r := r) id
  have hw : wires v ⊆ inputs _ := scoreVotes_wires id
  have he : test k r j = Voting.threshold j v := by
    funext z
    rw [test,Voting.threshold,show tally v z = score z from scoreVotes_tally id z]
  have hh : v.length = 2*halfway r := scoreVotes_length hr id
  rw [he]
  apply (cost_from_inputs (threshold_synthesis j v hw)).trans
  unfold halfway at hh ⊢
  omega

def tests (k r : ℕ) : Pool (k+(r+3)) :=
  {test k r (halfway r+1)} ∪ {test k r (halfway r)}

theorem tests_cost (hr : k+4 ≤ 2^r) : poolCost (tests k r) ≤ 36*halfway r :=
  (union_cost _ _).trans ((Nat.add_le_add (test_cost hr _) (test_cost hr _)).trans (by omega))

def shared (r : ℕ) (S : Pool k) : Pool (k+(r+3)) :=
  inputs _ ∪ (tests k r ∪ (fun g => g ∘ feed) '' S)

def embeddedPool (r : ℕ) (S : Pool k) : Pool (k+(r+3)) := embed r '' S

theorem post_all (r : ℕ) (S : Pool k) :
    ∀ h ∈ embeddedPool r S, Post (shared r S) h 11 := by
  rintro _ ⟨g,hg,rfl⟩
  have h₁ : test k r (halfway r+1) ∈ shared r S := Or.inr (Or.inl (Or.inl rfl))
  have h₂ : test k r (halfway r) ∈ shared r S := Or.inr (Or.inl (Or.inr rfl))
  have hf (i : Fin 3) : (fun z => flags z i) ∈ shared r S :=
    Or.inl ⟨Fin.natAdd k (Fin.natAdd r i),rfl⟩
  have hg' : g ∘ feed ∈ shared r S := Or.inr (Or.inr ⟨g,hg,rfl⟩)
  exact (Post.wire h₁).or ((Post.wire h₂).and (Post.vote (hf 0) (hf 1) hg' (hf 2)))

theorem shared_batch (hr : k+4 ≤ 2^r) (S : Pool k) (N : ℕ) :
    batchCost (shared r S) N ≤ batchCost S N + N*(5*k+36*halfway r) := by
  apply (batch_relative (S := shared r S) Set.Subset.rfl N).trans
  have ha := (batchCost_upper _ N).trans (Nat.mul_le_mul_left _ (tests_cost hr))
  have hb := (batchCost_upper _ N).trans (Nat.mul_le_mul_left _ (feed_cost k r))
  apply ((batch_union _ _ _).trans (Nat.add_le_add ha
    ((batch_substitution _ _ _).trans (Nat.add_le_add_right hb _)))).trans
  rw [Nat.mul_add N]
  omega


end QGCT.Gap.Slices.Lift
