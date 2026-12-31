module

public import QGCT.Gap.CutExtension

/-!
# Attaching one fresh input to a nonconstant output

AND and OR extensions have exactly one extra gate at every
batch size, for every number of auxiliary pools, and at every
integer price budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

open FourCube

variable {a b : Bool}

def connect (a u v : Bool) : Bool := if a then u || v else u && v

def pad (a : Bool) (f : BooleanFunction n) : BooleanFunction (n+1) :=
  fun x => connect a (x 0) (f (lowerBits x))

@[simp] theorem tail_cons (a : Bool) (x : BitString n) : lowerBits (withBit a x) = x := by
  funext i
  simp [withBit,lowerBits]

theorem flip_first (a : Bool) (x : BitString n) :
    Function.update (withBit a x) 0 (!a) = withBit (!a) x := by
  funext i
  induction i using Fin.cases with
  | zero => simp [withBit]
  | succ i => simp [withBit]

theorem flip_tail (a : Bool) (x : BitString n) (i : Fin n) :
    Function.update (withBit a x) i.succ (!(withBit a x i.succ)) =
      withBit a (Function.update x i (!(x i))) := by
  funext j
  induction j using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl
  | succ j =>
    by_cases he : j = i
    · subst j; simp [withBit]
    simp [withBit,he]

@[simp] theorem pad_active (a : Bool) (f : BooleanFunction n) (x : BitString n) :
    pad a f (withBit (!a) x) = f x := by
  cases a <;> simp [pad,connect,show ∀ a, withBit a x 0 = a by intro a; rfl]

@[simp] theorem pad_constant (a : Bool) (f : BooleanFunction n) (x : BitString n) :
    pad a f (withBit a x) = a := by
  cases a <;> simp [pad,connect,show ∀ a, withBit a x 0 = a by intro a; rfl]

theorem pad_first (a : Bool) (hf : Function.Surjective f) : Uses (pad a f) 0 := by
  obtain ⟨x,hx⟩ := hf (!a)
  exact ⟨withBit a x,by
    change pad a f (Function.update _ 0 (!a)) ≠ pad a f _
    rw [flip_first,pad_active,pad_constant,hx]
    simp⟩

theorem pad_tail (a : Bool) (hf : Uses f i) : Uses (pad a f) i.succ := by
  obtain ⟨x,hx⟩ := hf
  exact ⟨withBit (!a) x,by rw [flip_tail,pad_active,pad_active]; exact hx⟩

theorem pad_essential (a : Bool) (hn : 0 < n) (hf : UsesEveryBit f) :
    UsesEveryBit (pad a f) := by
  intro j
  induction j using Fin.cases with
  | zero => exact pad_first a (essential_surjective hn hf)
  | succ j => exact pad_tail a (hf j)

theorem pad_onto (a : Bool) (hf : Function.Surjective f) : Function.Surjective (pad a f) := by
  intro b
  obtain ⟨x,hx⟩ := hf b
  exact ⟨withBit (!a) x,(pad_active a f x).trans hx⟩

theorem connect_mono : ∀ a b c d e : Bool, b ≤ d → c ≤ e → connect a b c ≤ connect a d e :=
  by decide

theorem pad_mono (a : Bool) (hf : Monotone f) : Monotone (pad a f) :=
  fun _ _ h => connect_mono _ _ _ _ _ (h 0) (hf (fun i => h i.succ))

theorem pad_inj (hf : Function.Surjective f) (he : pad a f = pad b g) :
    a = b ∧ f = g := by
  have hab : a = b := by
    by_contra h
    have hh : b = !a := by cases a <;> cases b <;> simp_all
    obtain ⟨x,hx⟩ := hf a
    have hu := congrFun he (withBit b x)
    rw [pad_constant,hh,pad_active,hx] at hu
    simp at hu
  subst b
  exact ⟨rfl,funext fun x => by simpa using congrFun he (withBit (!a) x)⟩

theorem pad_build (a : Bool) (f : BooleanFunction n) : Build {f ∘ lowerBits} {pad a f} 1 := by
  have hl : control n ∈ ready {f ∘ lowerBits} := Or.inr ⟨0,rfl⟩
  have hr : f ∘ lowerBits ∈ ready {f ∘ lowerBits} := Or.inl rfl
  cases a
  · exact (build_and hl hr).keep (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  exact (build_or hl hr).keep (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

theorem pad_exact (a : Bool) (hf : Function.Surjective f) : Shift {f} {pad a f} 1 := by
  refine one_extension (a := !a) (funext (pad_active a f)) hf (pad_first _ hf) (pad_build _ _) ?_
  have hh : Voting.coordinates (lowerBits (n := n)) ⊆ inputs (n+1) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,rfl⟩
  rw [free_inputs hh]

end QGCT.Gap.Slices.Cut
