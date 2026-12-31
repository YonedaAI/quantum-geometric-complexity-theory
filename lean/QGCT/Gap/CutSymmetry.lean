module

public import QGCT.Gap.CutPad

/-!
# Recovering the location of an added input

In a nested sequence of alternating conjunctions and disjunctions
the outermost input is the only coordinate that can force the outer
absorbing value. Its index and the previous function are recoverable
from the new truth table.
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

variable {a : Bool} {e : Equiv.Perm (Fin n)} {l r : Fin (n+1)}

def relabel (e : Equiv.Perm (Fin n)) (x : BitString n) := x ∘ e

@[simp] theorem inverse (e : Equiv.Perm (Fin n)) (x : BitString n) :
    relabel e (relabel e.symm x) = x := by
  funext j
  simp [relabel]

theorem relabel_exact (e : Equiv.Perm (Fin n)) (hf : Function.Surjective f) :
    Shift {f} {f ∘ relabel e} 0 := by
  have hs : Simple (relabel e.symm) := fun i _ => ⟨e.symm i,fun _ => rfl⟩
  have hh : Voting.coordinates (relabel e) ⊆ inputs n := by
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  rw [← Set.image_singleton (f := fun g : BooleanFunction n => g ∘ relabel e)]
  exact retraction hs (inverse e) (by simpa) (Nat.zero_le _) (free_inputs hh).le

theorem relabel_onto (e : Equiv.Perm (Fin n)) (hf : Function.Surjective f) :
    Function.Surjective (f ∘ relabel e) := by
  intro b
  obtain ⟨x,hx⟩ := hf b
  exact ⟨relabel e.symm x,by simp [hx]⟩

theorem relabel_uses (e : Equiv.Perm (Fin n)) (hf : UsesEveryBit f) :
    UsesEveryBit (f ∘ relabel e) := by
  intro i
  obtain ⟨x,hx⟩ := hf (e.symm i)
  let y := relabel e.symm x
  have he : relabel e (Function.update y i (!(y i))) =
      Function.update x (e.symm i) (!(x (e.symm i))) := by
    funext j
    by_cases h : j = e.symm i
    · subst j
      simp [relabel,y]
    have h' : e j ≠ i := fun he => h (e.injective (he.trans (e.apply_symm_apply i).symm))
    simp [relabel,y,h,h']
  exact ⟨y,by rw [Function.comp_apply,he,Function.comp_apply,inverse]; exact hx⟩

theorem relabel_mono (e : Equiv.Perm (Fin n)) (hf : Monotone f) : Monotone (f ∘ relabel e) :=
  fun _ _ h => hf (fun i => h (e i))

def Escapes (a : Bool) (f : BooleanFunction n) : Prop :=
  ∀ i b, ∃ x, x i = b ∧ f x = !a

theorem relabel_escape (e : Equiv.Perm (Fin n)) (hf : Escapes a f) :
    Escapes a (f ∘ relabel e) := by
  intro i b
  obtain ⟨x,hi,hx⟩ := hf (e.symm i) b
  exact ⟨relabel e.symm x,hi,by simp [hx]⟩

theorem pad_escape (a : Bool) (hf : Function.Surjective f) : Escapes (!a) (pad a f) := by
  intro i b
  obtain ⟨x,hx⟩ := hf a
  induction i using Fin.cases with
  | zero =>
    refine ⟨withBit b x,rfl,?_⟩
    change connect a b (f (lowerBits (withBit b x))) = _
    rw [tail_cons,hx]
    cases a <;> cases b <;> rfl
  | succ j =>
    exact ⟨withBit a (fun _ => b),by simp [withBit],by simp⟩

def place (a : Bool) (l : Fin (n+1)) (f : BooleanFunction n) : BooleanFunction (n+1) :=
  pad a f ∘ relabel (Equiv.swap 0 l)

theorem place_exact (a : Bool) (l : Fin (n+1)) (hf : Function.Surjective f) :
    Shift {f} {place a l f} 1 := by
  exact (pad_exact a hf).trans (relabel_exact _ (pad_onto a hf))

theorem place_forces (a : Bool) (l : Fin (n+1)) (f : BooleanFunction n)
    (x : BitString (n+1)) (hx : x l = a) : place a l f x = a := by
  have h : relabel (Equiv.swap 0 l) x 0 = a := by simp [relabel,hx]
  unfold place
  rw [Function.comp_apply,pad,h]
  cases a <;> rfl

theorem place_unique (hf : Escapes a f) (he : place a l f = place a r g) :
    l = r ∧ f = g := by
  let e := Equiv.swap 0 l
  have hl : l = r := by
    by_contra hn
    have hj : e.symm r ≠ 0 := by
      intro h
      have hu := congrArg e h
      simp [e] at hu
      exact hn hu.symm
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hj
    obtain ⟨x,hx,hf⟩ := hf j a
    let y := relabel e.symm (withBit (!a) x)
    have hy : y r = a := by
      change withBit (!a) x (e.symm r) = _
      rw [← hj]
      simpa [withBit] using hx
    have hu : place a l f y = !a := by
      change pad a f (relabel e (relabel e.symm (withBit (!a) x))) = _
      rw [inverse,pad_active,hf]
    rw [he,place_forces _ _ _ _ hy] at hu
    simp at hu
  subst r
  refine ⟨rfl,funext fun x => ?_⟩
  have h := congrFun he (relabel e.symm (withBit (!a) x))
  change pad a f (relabel e _) = pad a g (relabel e _) at h
  rw [inverse,pad_active,pad_active] at h
  exact h

end QGCT.Gap.Slices.Cut
