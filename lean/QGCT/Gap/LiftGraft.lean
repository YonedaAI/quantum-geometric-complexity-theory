module

public import QGCT.Gap.LiftBatch

/-!
# Grafting a monotone self-dual function onto one input

The diagonal supplies a projection section. Hence both input
substitutions are monotone and self-dual, preserving every two-row
cost and the entire spectrum of integer prices. Essentiality of
the outer input also supplies a literal or complemented restriction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting FourCube

variable {n m : ℕ} {f : BooleanFunction (n+1)} {h : BooleanFunction m}

def front (z : BitString (n+m)) : BitString n := fun i => z (i.castAdd m)
def rear (z : BitString (n+m)) : BitString m := fun i => z (Fin.natAdd n i)

@[simp] theorem front_append (x : BitString n) (y : BitString m) :
    front (Fin.append x y) = x := funext fun _ => Fin.append_left _ _ _

@[simp] theorem rear_append (x : BitString n) (y : BitString m) :
    rear (Fin.append x y) = y := funext fun _ => Fin.append_right _ _ _

def replace (n : ℕ) (h : BooleanFunction m) (z : BitString (n+m)) : BitString (n+1) :=
  Fin.cons (h (rear z)) (front z)

def graft (f : BooleanFunction (n+1)) (h : BooleanFunction m) : BooleanFunction (n+m) :=
  f ∘ replace n h

def duplicate (m : ℕ) (x : BitString (n+1)) : BitString (n+m) :=
  Fin.append (lowerBits x) (fun _ => x 0)

theorem diagonal (hm : Monotone h) (hd : SelfDual h) (b : Bool) :
    h (fun _ => b) = b := by
  have h₀ := hm (show (fun _ : Fin m => false) ≤ (fun _ => true) from fun _ => by simp)
  have h₁ : h (fun _ => true) = !(h (fun _ => false)) := hd (fun _ => false)
  rw [h₁] at h₀
  have hf : h (fun _ => false) = false := by
    have h' := Bool.le_iff_imp.mp h₀
    cases he : h (fun _ => false) <;> simp [he] at h' ⊢
  cases b
  · exact hf
  rw [h₁,hf]; rfl

theorem replace_mono (n : ℕ) (hm : Monotone h) : Monotone (replace n h) := by
  intro x y he i
  induction i using Fin.cases with
  | zero => exact hm (show rear x ≤ rear y from fun i => he (Fin.natAdd _ i))
  | succ i => simpa [replace,front] using he (i.castAdd m)

theorem replace_dual (n : ℕ) (hd : SelfDual h) (z : BitString (n+m)) :
    replace n h (mirror z) = mirror (replace n h z) := by
  funext i
  induction i using Fin.cases with
  | zero => exact hd (rear z)
  | succ i => simp [replace,mirror,front]

theorem duplicate_mono (n m : ℕ) : Monotone (duplicate (n := n) m) := by
  intro x y h i
  induction i using Fin.addCases with
  | left i => simpa [duplicate,lowerBits] using h i.succ
  | right i => simpa [duplicate] using h 0

theorem duplicate_dual (m : ℕ) (x : BitString (n+1)) :
    duplicate m (mirror x) = mirror (duplicate m x) := by
  funext i
  induction i using Fin.addCases <;> simp [duplicate,mirror,lowerBits]

theorem replace_duplicate (hm : Monotone h) (hd : SelfDual h) (x : BitString (n+1)) :
    replace n h (duplicate m x) = x := by
  simp only [replace,duplicate,rear_append,front_append,diagonal hm hd]
  exact Fin.cons_self_tail _

def equivalent (f : BooleanFunction (n+1)) (hm : Monotone h) (hd : SelfDual h) :
    Mutual f (graft f h) where
  left := ⟨_,replace_mono n hm,replace_dual n hd⟩
  right := ⟨_,duplicate_mono n m,duplicate_dual m⟩
  first := rfl
  second := funext fun x => congrArg f (replace_duplicate hm hd x)

theorem graft_append (f : BooleanFunction (n+1)) (h : BooleanFunction m)
    (x : BitString n) (y : BitString m) :
    graft f h (Fin.append x y) = f (Fin.cons (h y) x) := by
  simp [graft,replace]

theorem literal (hf : UsesEveryBit f) :
    ∃ x : BitString n, ∃ b : Bool, ∀ a : Bool, f (Fin.cons a x) = (a ^^ b) := by
  obtain ⟨x,hx⟩ := hf 0
  have he : f (Fin.cons (!(x 0)) (lowerBits x)) ≠ f (Fin.cons (x 0) (lowerBits x)) := by
    have hu : Fin.cons (x 0) (lowerBits x) = x := Fin.cons_self_tail x
    rw [← Fin.update_cons_zero (x 0),hu]
    exact hx
  refine ⟨lowerBits x,f (Fin.cons false (lowerBits x)),?_⟩
  cases h₀ : x 0 <;> cases h₁ : f (Fin.cons false (lowerBits x)) <;>
    cases h₂ : f (Fin.cons true (lowerBits x)) <;> intro a <;> cases a <;>
      simp [h₀,h₁,h₂] at he ⊢


end QGCT.Gap.Slices.Lift
