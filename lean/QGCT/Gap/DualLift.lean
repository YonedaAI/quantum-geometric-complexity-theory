module

public import QGCT.Gap.ProfileRestriction
public import QGCT.Gap.SignedExact

/-!
# Two self-dual extensions of a Boolean system

In orientation a the new control input equals the constant a after
extension. Thus a gate using that constant as its third majority
operand becomes free on two-row profiles.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d : ℕ} {S T : Pool n} {f : BooleanFunction n}

def control (n : ℕ) : BooleanFunction (n+1) := fun x => x 0

def lowerBits (x : BitString (n+1)) : BitString n := fun i => x i.succ

def dualWire (a : Bool) (f : BooleanFunction n) : BooleanFunction (n+1) := fun x =>
  if x 0 = a then f (lowerBits x) else !(f (mirror (lowerBits x)))

def dualSystem (a : Bool) (S : Pool n) : Pool (n+1) := dualWire a '' S

theorem dualWire_isDual (a : Bool) (f : BooleanFunction n) : SelfDual (dualWire a f) := by
  intro x
  change (if (!(x 0)) = a then f (mirror (lowerBits x)) else !(f (mirror (mirror (lowerBits x))))) =
    !(dualWire a f x)
  cases a <;> cases he : x 0 <;> simp [dualWire,he]

theorem dualSystem_isDual (a : Bool) (S : Pool n) : DualPool (dualSystem a S) := by
  rintro _ ⟨f,_,rfl⟩
  exact dualWire_isDual _ _

theorem dualWire_input (a : Bool) (i : Fin n) :
    dualWire a (fun x : BitString n => x i) = fun x => x i.succ := by
  funext x
  simp [dualWire,mirror,lowerBits]

theorem dualSystem_inputs (a : Bool) (n : ℕ) : dualSystem a (inputs n) ⊆ inputs (n+1) := by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨i.succ,(dualWire_input a i).symm⟩

theorem dualSystem_hull (a : Bool) (hf : f ∈ hull d S) :
    dualWire a f ∈ hull d (dualSystem a S) := by
  intro x
  let y : Fin d → BitString n := fun i =>
    if x i 0 = a then lowerBits (x i) else mirror (lowerBits (x i))
  obtain ⟨g,hg,he⟩ := mem_hull.mp hf y
  refine ⟨_,⟨g,hg,rfl⟩,funext fun i => ?_⟩
  have hu := congrFun he i
  by_cases h : x i 0 = a <;> simp only [dualWire,Function.comp_apply,y,h,ite_true,ite_false] at hu ⊢
  · exact hu
  exact congrArg Bool.not hu

theorem dualSystem_mono (a : Bool) (h : T ⊆ hull d S) :
    dualSystem a T ⊆ hull d (dualSystem a S) := by
  rintro _ ⟨f,hf,rfl⟩
  exact dualSystem_hull a (h hf)

theorem dualWire_restrict (a : Bool) (f : BooleanFunction n) : dualWire a f ∘ withBit a = f := by
  funext x
  have he : lowerBits (withBit a x) = x := by funext i; simp [lowerBits,withBit]
  rw [Function.comp_apply,dualWire,ite_eq_left (show withBit a x 0 = a by rfl),he]

theorem dualSystem_restrict (a : Bool) (S : Pool n) :
    substitute (withBit a) (dualSystem a S) = S := by
  ext f
  simp [substitute,dualSystem,dualWire_restrict]

theorem dualSystem_upper (a : Bool) (S : Pool n) :
    profileCost 2 S ≤ 1+inversions (dualSystem a S) := by
  rw [← dual_exact (dualSystem_isDual a S)]
  simpa only [dualSystem_restrict] using fix_cost 2 a (dualSystem a S)

theorem dualWire_const (a c : Bool) :
    dualWire a (fun _ : BitString n => c) =
      if c = a then control n else (fun x => !(control n x)) := by
  funext x
  cases a <;> cases c <;> cases he : x 0 <;> simp [dualWire,control,he]

theorem dualWire_neg (a : Bool) (f : BooleanFunction n) :
    dualWire a (fun x => !(f x)) = fun x => !(dualWire a f x) := by
  funext x
  unfold dualWire
  split <;> rfl

theorem dualWire_and (a : Bool) (f g : BooleanFunction n) :
    dualWire a (fun x => f x && g x) =
      medianWire (dualWire a f) (dualWire a g) (dualWire a (fun _ => false)) := by
  funext x
  simp only [dualWire,medianWire,med]
  split
  · simp
  generalize f _ = u
  generalize g _ = v
  cases u <;> cases v <;> decide

theorem dualWire_or (a : Bool) (f g : BooleanFunction n) :
    dualWire a (fun x => f x || g x) =
      medianWire (dualWire a f) (dualWire a g) (dualWire a (fun _ => true)) := by
  funext x
  simp only [dualWire,medianWire,med]
  split
  · generalize f _ = u
    generalize g _ = v
    cases u <;> cases v <;> decide
  simp

end QGCT.Gap.Slices
