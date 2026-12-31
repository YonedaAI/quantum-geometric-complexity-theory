module

public import QGCT.Gap.CutPrice

/-!
# Exact transfer through input and output extensions

An arbitrary pool may be computed by feeding it substituted
inputs and processing its outputs. If a restriction recovers
the pool and pins as many charged inputs as the two additional
computations cost, all inequalities are equalities.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

open Voting

variable {b c d : ℕ} {U : Pool m} {φ : BitString n → BitString m}
  {u : BooleanFunction m}

theorem build_units (p : SubmodPrice n b) (h : Build S T c) :
    p.value T ≤ p.value S + c*b := by
  have hs : p.value (ready S) ≤ p.value S := by
    simpa only [ready,p.free,Nat.add_zero] using price_union p S (inputs n)
  exact ((p.mono Set.subset_union_left).trans (run_units p h)).trans (Nat.add_le_add_right hs _)

theorem extension (hρ : Simple ρ) (hs : U ⊆ project ρ S) (hd : d ≤ (paid ρ S).card)
    (h : Build ((fun f => f ∘ φ) '' U) S c) (hw : poolCost (coordinates φ) + c ≤ d) :
    Shift U S d := by
  refine shift_of_cut hρ hs hd (fun R N => ?_) (fun {b} p => ?_)
  · exact (reserve_substitute φ U h R N).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _)
  refine ⟨pullback p φ,?_⟩
  have he : p.value (coordinates φ) ≤ poolCost (coordinates φ)*b := p.value_le _
  linarith only [build_units p h,pullback_bound p φ U,he,Nat.mul_le_mul_right b hw]

theorem retraction (hρ : Simple ρ) (he : Function.LeftInverse φ ρ)
    (hu : ∀ f ∈ U, Function.Surjective f)
    (hd : d ≤ (paid ρ ((fun f => f ∘ φ) '' U)).card) (hw : poolCost (coordinates φ) ≤ d) :
    Shift U ((fun f => f ∘ φ) '' U) d := by
  refine extension (φ := φ) (c := 0) hρ ?_ hd (.refl _) hw
  intro f hf
  have hh : (f ∘ φ) ∘ ρ = f := funext fun x => congrArg f (he x)
  refine ⟨f ∘ φ,⟨f,hf,rfl⟩,?_,hh⟩
  rintro ⟨b,hb⟩
  obtain ⟨x,hx⟩ := hu f hf (!b)
  rw [hh] at hb
  rw [hb] at hx
  simp at hx

theorem live_of_surjective (he : f ∘ ρ = u) (hu : Function.Surjective u) :
    Live ρ f := by
  rintro ⟨b,hb⟩
  obtain ⟨x,hx⟩ := hu (!b)
  rw [← he,hb] at hx
  simp at hx

theorem surjective_of_uses (h : Uses f i) : Function.Surjective f := by
  obtain ⟨x,hx⟩ := h
  intro b
  by_cases he : f x = b
  · exact ⟨x,he⟩
  refine ⟨Function.update x i (!(x i)),?_⟩
  revert he hx
  generalize f (Function.update x i (!(x i))) = a
  generalize f x = c
  cases a <;> cases b <;> cases c <;> decide

theorem essential_surjective (hn : 0 < n) (h : FourCube.UsesEveryBit f) :
    Function.Surjective f := surjective_of_uses (h ⟨0,hn⟩)

theorem simple_fix (a : Bool) (n : ℕ) : Simple (withBit (n := n) a) := by
  intro i
  induction i using Fin.cases with
  | zero =>
    exact fun h => (h ⟨a,funext fun x => by simp [withBit]⟩).elim
  | succ j => exact fun _ => ⟨j,fun x => by simp [withBit]⟩

theorem pinned_fix (a : Bool) (n : ℕ) : Pinned (withBit (n := n) a) 0 :=
  constant (a := a) (funext fun x => by simp [withBit])

theorem free_inputs (h : coordinates φ ⊆ inputs n) : poolCost (coordinates φ) = 0 := by
  rw [← batchCost_one,Lift.batch_inputs h]

theorem one_extension {f : BooleanFunction (n+1)} {g : BooleanFunction n}
    {φ : BitString (n+1) → BitString n} {a : Bool}
    (he : f ∘ withBit a = g) (hg : Function.Surjective g) (hf : Uses f 0)
    (h : Build {g ∘ φ} {f} c) (hw : poolCost (coordinates φ)+c ≤ 1) :
    Shift {g} {f} 1 := by
  have hl := live_of_surjective he hg
  refine extension (φ := φ) (c := c) (simple_fix a n) ?_ ?_ ?_ hw
  · rw [project_singleton hl,he]
  · exact card_pos.mpr ⟨0,charge (pinned_fix _ _) (Set.mem_singleton _) hf hl⟩
  simpa only [Set.image_singleton] using h

end QGCT.Gap.Slices.Cut
