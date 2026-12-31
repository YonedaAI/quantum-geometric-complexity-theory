module

public import QGCT.Gap.ProfileDensity
public import QGCT.Gap.InversionSingleton

/-!
# A two-bit encoding of negation-only complexity

The 01 slice computes f and the 10 slice computes its dual. The other
two slices are fixed. The input tags themselves encode the constants.
Majority of three available wires is invisible on any two rows.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {f g h : BooleanFunction n} {S : Pool n}

def med (a b c : Bool) := (a && b) || (b && c) || (c && a)

def medianWire (f g h : BooleanFunction n) : BooleanFunction n := fun x => med (f x) (g x) (h x)

theorem med_pair (a b c u v w : Bool) :
    (a = med a b c ∧ u = med u v w) ∨ (b = med a b c ∧ v = med u v w) ∨
      (c = med a b c ∧ w = med u v w) := by decide +revert

theorem median_invisible (hf : f ∈ S) (hg : g ∈ S) (hh : h ∈ S) :
    medianWire f g h ∈ hull 2 S := by
  intro x
  rcases med_pair (f (x 0)) (g (x 0)) (h (x 0)) (f (x 1)) (g (x 1)) (h (x 1)) with
    ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine ⟨f,hf,funext fun i => ?_⟩
    fin_cases i
    · exact h₁
    exact h₂
  · refine ⟨g,hg,funext fun i => ?_⟩
    fin_cases i
    · exact h₁
    exact h₂
  refine ⟨h,hh,funext fun i => ?_⟩
  fin_cases i
  · exact h₁
  exact h₂

def leftTag (n : ℕ) : BooleanFunction (n+2) := fun x => x 0
def rightTag (n : ℕ) : BooleanFunction (n+2) := fun x => x 1

def signedWire (f : BooleanFunction n) : BooleanFunction (n+2) := fun x =>
  match x 0, x 1 with
  | false,false => false
  | true,true => true
  | false,true => f (fun i => x i.succ.succ)
  | true,false => !(f (fun i => !(x i.succ.succ)))

def face (x : BitString n) : BitString (n+2) := Fin.cons false (Fin.cons true x)

def readWire (g : BooleanFunction (n+2)) : BooleanFunction n := g ∘ face

@[simp] theorem read_signed (f : BooleanFunction n) : readWire (signedWire f) = f := by
  funext x
  change f (fun i => face x i.succ.succ) = f x
  simp [face]

theorem signed_dual (f : BooleanFunction n) (x : BitString (n+2)) :
    signedWire f (fun i => !(x i)) = !(signedWire f x) := by
  cases h₁ : x 0 <;> cases h₂ : x 1 <;> simp [signedWire,h₁,h₂]

theorem signed_const (a : Bool) :
    signedWire (n := n) (fun _ => a) = if a then rightTag n else leftTag n := by
  funext x
  cases a <;> cases h₁ : x 0 <;> cases h₂ : x 1 <;> simp [signedWire,leftTag,rightTag,h₁,h₂]

theorem signed_input (i : Fin n) :
    signedWire (fun x : BitString n => x i) =
      medianWire (leftTag n) (rightTag n) (fun x => x i.succ.succ) := by
  funext x
  cases h₁ : x 0 <;> cases h₂ : x 1 <;>
    simp [signedWire,medianWire,med,leftTag,rightTag,h₁,h₂]

theorem signed_not (f : BooleanFunction n) :
    signedWire (fun x => !(f x)) =
      medianWire (leftTag n) (rightTag n) (fun x => !(signedWire f x)) := by
  funext x
  cases h₁ : x 0 <;> cases h₂ : x 1 <;>
    simp [signedWire,medianWire,med,leftTag,rightTag,h₁,h₂]

theorem signed_and (f g : BooleanFunction n) :
    signedWire (fun x => f x && g x) =
      medianWire (signedWire f) (signedWire g) (leftTag n) := by
  funext x
  cases h₁ : x 0 <;> cases h₂ : x 1 <;>
    simp [signedWire,medianWire,med,leftTag,h₁,h₂]
  generalize f _ = a
  generalize g _ = b
  cases a <;> cases b <;> decide

theorem signed_or (f g : BooleanFunction n) :
    signedWire (fun x => f x || g x) =
      medianWire (signedWire f) (signedWire g) (rightTag n) := by
  funext x
  cases h₁ : x 0 <;> cases h₂ : x 1 <;>
    simp [signedWire,medianWire,med,rightTag,h₁,h₂]
  generalize f _ = a
  generalize g _ = b
  cases a <;> cases b <;> decide

def signedPool (S : Pool n) : Pool (n+2) := signedWire '' S

def readPool (U : Pool (n+2)) : Pool n := readWire '' U

@[simp] theorem read_signedPool (S : Pool n) : readPool (signedPool S) = S := by
  ext f
  simp [signedPool,readPool]

theorem leftTag_mem (n : ℕ) : leftTag n ∈ inputs (n+2) := ⟨0,rfl⟩
theorem rightTag_mem (n : ℕ) : rightTag n ∈ inputs (n+2) := ⟨1,rfl⟩

theorem signed_inputs (n : ℕ) : signedPool (inputs n) ⊆ hull 2 (inputs (n+2)) := by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  rw [signed_input]
  exact median_invisible (leftTag_mem _) (rightTag_mem _) ⟨i.succ.succ,rfl⟩

theorem read_inputs (n : ℕ) : readPool (inputs (n+2)) ⊆ monotonePool n := by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  change Monotone (fun x : BitString n => face x i)
  intro x y h
  induction i using Fin.cases with
  | zero => exact le_rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => exact le_rfl
    | succ k => simpa [face] using h k

end QGCT.Gap.Slices
