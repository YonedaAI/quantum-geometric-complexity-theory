module

public import QGCT.Gap.LiftSeparation

/-!
# Shared postprocessing of a whole pool at any batch size

Enumerate the currently available pool as formal inputs. Construct
each desired output from these inputs. Only the sum of the extra
gate counts is charged above the cost of the initial pool, even
when each output reads a different subset of the pool.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting

variable {n c d : ℕ} {S T : Pool n} {f g : BooleanFunction n}

def ports (S : Pool n) (x : BitString n) : BitString (Fintype.card S) :=
  fun i => ((Fintype.equivFin S).symm i).val x

theorem ports_available (S : Pool n) : coordinates (ports S) ⊆ S := by
  rintro _ ⟨i,rfl⟩
  exact ((Fintype.equivFin S).symm i).property

def Post (S : Pool n) (f : BooleanFunction n) (c : ℕ) : Prop :=
  ∃ g : BooleanFunction (Fintype.card S), g ∘ ports S = f ∧
    Synthesis interpretation (inputs (Fintype.card S)) {g} c

theorem Post.wire (hf : f ∈ S) : Post S f 0 := by
  let i := Fintype.equivFin S ⟨f,hf⟩
  exact ⟨fun x => x i,funext fun x => by simp [ports,i],Synthesis.of_mem ⟨i,rfl⟩⟩

theorem Post.neg (h : Post S f c) : Post S (fun x => !(f x)) (c+1) := by
  obtain ⟨v,rfl,hv⟩ := h
  exact ⟨_,rfl,hv.not⟩

theorem Post.and (hf : Post S f c) (hg : Post S g d) : Post S (fun x => f x && g x) (c+d+1) := by
  obtain ⟨v,rfl,hv⟩ := hf
  obtain ⟨w,rfl,hw⟩ := hg
  exact ⟨_,rfl,hv.and hw⟩

theorem Post.or (hf : Post S f c) (hg : Post S g d) : Post S (fun x => f x || g x) (c+d+1) := by
  obtain ⟨v,rfl,hv⟩ := hf
  obtain ⟨w,rfl,hw⟩ := hg
  exact ⟨_,rfl,hv.or hw⟩

theorem Post.batch (h : ∀ f ∈ T, Post S f c) (N : ℕ) :
    batchCost T N ≤ batchCost S N + N*(T.toFinset.card*c) := by
  have hw (i : T) := h i.val i.property
  unfold Post at hw
  choose v he hv using hw
  have hs : T ⊆ (fun g => g ∘ ports S) '' Set.range v := by
    intro f hf
    exact ⟨v ⟨f,hf⟩,⟨_,rfl⟩,he ⟨f,hf⟩⟩
  have hu : poolCost (Set.range v) ≤ T.toFinset.card*c := by
    apply (range_cost v).trans
    have h' := sum_le_sum (s := univ) (fun i _ => (hv i).complexity_le)
    simpa [Set.toFinset_card] using h'
  exact ((batch_mono hs N).trans (batch_substitution _ _ _)).trans
    (Nat.add_le_add (batch_mono (ports_available S) N)
      ((batchCost_upper _ _).trans (Nat.mul_le_mul_left _ hu)))


end QGCT.Gap.Slices.Lift
