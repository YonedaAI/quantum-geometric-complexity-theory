module

public import QGCT.Gap.CutLocal

/-!
# Changing the distinguished input for a local test

The surviving cube is allowed to keep the old coordinate count.
This lets different tests share one ambient indexing system.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

open Branch

variable {N c d : ℕ} {u : BooleanFunction m}

def pin (i : Fin n) (a : Bool) (x : BitString n) := Function.update x i a

def dropAt (i : Fin (n+1)) (x : BitString (n+1)) := lowerBits (relabel (Equiv.swap 0 i) x)

theorem drop_simple (i : Fin (n+1)) : Simple (dropAt i) :=
  fun j _ => ⟨Equiv.swap 0 i j.succ,fun _ => rfl⟩

theorem fill (i : Fin (n+1)) (a : Bool) (x : BitString (n+1)) :
    relabel (Equiv.swap 0 i) (withBit a (dropAt i x)) = pin i a x := by
  let e := Equiv.swap 0 i
  funext j
  change withBit a (dropAt i x) (e j) = Function.update x i a j
  by_cases hj : j = i
  · subst j
    simp [e,withBit]
  have hh : e j ≠ 0 := fun h => hj (e.injective (h.trans (Equiv.swap_apply_right _ _).symm))
  obtain ⟨k,hk⟩ := Fin.exists_succ_eq_of_ne_zero hh
  rw [← hk,Function.update_of_ne hj]
  have he : e k.succ = j := by rw [hk]; simp [e]
  simp only [withBit,Fin.cons_succ]
  exact congrArg x he

theorem pin_change (hu : Uses f i) : ∃ x, f (pin i false x) ≠ f (pin i true x) := by
  obtain ⟨x,hx⟩ := hu
  refine ⟨x,?_⟩
  have hs : pin i (x i) x = x := Function.update_eq_self i x
  cases he : x i <;> rw [he] at hs hx
  · rw [hs]
    exact hx.symm
  rw [hs]
  exact hx

theorem Bound.pivot_aux {f : BooleanFunction (n+1)} {i : Fin (n+1)}
    (hu : Uses f i) (hv : ∀ a, Function.Surjective (f ∘ pin i a))
    (hl : Bound (f ∘ pin i false) N c) (hr : Bound (f ∘ pin i true) N d) :
    Bound f N ((c+d+3*N+1)/2) := by
  let e := Equiv.swap 0 i
  let g := f ∘ relabel e
  have he (a) : cof a g ∘ dropAt i = f ∘ pin i a :=
    funext fun x => congrArg f (fill i a x)
  obtain ⟨x,hx⟩ := pin_change hu
  have hs : Strong (dropAt i x) g := by
    refine ⟨?_,fun a => ?_⟩
    · exact (congrFun (he false) x).trans_ne (hx.trans_eq (congrFun (he true) x).symm)
    rintro ⟨b,hb⟩
    apply live_of_surjective (he a) (hv a)
    exact ⟨b,by rw [hb]; rfl⟩
  have hh := Bound.first hs
    (hl.project (drop_simple i) (he false) (hv false))
    (hr.project (drop_simple i) (he true) (hv true))
  have hρ : Simple (relabel e) := fun j _ => ⟨e j,fun _ => rfl⟩
  exact hh.project hρ rfl (relabel_onto _ (surjective_of_uses hu))

theorem Bound.pivot (hu : Uses f i) (hv : ∀ a, Function.Surjective (f ∘ pin i a))
    (hl : Bound (f ∘ pin i false) N c) (hr : Bound (f ∘ pin i true) N d) :
    Bound f N ((c+d+3*N+1)/2) := by
  cases n
  · exact Fin.elim0 i
  exact pivot_aux hu hv hl hr

theorem Bound.round (hu : Uses f i) (hv : ∀ a, Function.Surjective (f ∘ pin i a))
    (h : ∀ a, Bound (f ∘ pin i a) N c) : Bound f N (c+(3*N+1)/2) :=
  (pivot hu hv (h false) (h true)).down (by omega)

end QGCT.Gap.Slices.Cut
