module

public import QGCT.Cycles.SatCloudReframe

/-!
# Cancellation in the raw census under length-preserving involutions
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

variable {T : Word → Word}

theorem total_fixed (n : ℕ) (hT : ∀ x, (T x).length = x.length)
    (hi : Function.Involutive T) (g h : Word → Bool)
    (hg : ∀ x, g (T x) = g x)
    (he : ∀ x, T x = x → g x = h x)
    (hh : ∀ x, h x = true → T x = x) :
    total n g = total n h := by
  let π : BitString n → BitString n := fun v => PolynomialPanel.bits n (T (List.ofFn v))
  have hp (v : BitString n) : List.ofFn (π v) = T (List.ofFn v) := by
    apply List.ext_getElem
    · simp [hT]
    intro i hi hi'
    simp only [π,List.getElem_ofFn,PolynomialPanel.bits,List.getElem?_eq_getElem hi',
      Option.getD_some]
  have hx (v : BitString n) : π (π v) = v :=
    List.ofFn_injective (by rw [hp,hp,hi])
  have hs (x : Word) : h (T x) = h x := by
    by_cases hx : T x = x
    · rw [hx]
    have h₁ := Bool.eq_false_iff.mpr (mt (hh x) hx)
    have h₂ := Bool.eq_false_iff.mpr (mt (hh (T x)) (by rw [hi]; exact Ne.symm hx))
    rw [h₁,h₂]
  apply sub_eq_zero.mp
  rw [total,total,← sum_sub_distrib]
  refine sum_involution (fun u _ => π u) (fun u _ => ?_) (fun u _ hne hu => ?_)
    (fun _ _ => mem_univ _) (fun u _ => hx u)
  · rw [hp,hg,hs,BooleanRing.add_self]
  exact hne (sub_eq_zero.mpr (he _ ((hp u).symm.trans (congrArg List.ofFn hu))))

def exchange : Word → Word
  | true :: b :: x => true :: (!b) :: x
  | x => x

theorem exchange_length (x : Word) : (exchange x).length = x.length := by
  match x with
  | [] | [true] | false::_ | true::_::_ => rfl

theorem exchange_twice : Function.Involutive exchange := by
  intro x
  match x with
  | [] | [true] | false::_ => rfl
  | true::b::x => simp [exchange]

theorem exchange_fixed (x : Word) : exchange x = x ↔ bare x = true := by
  match x with
  | [] | [true] | false::_ => exact iff_of_true rfl rfl
  | true::b::x => simp [exchange,bare]

def pairNames := lift (lift exchange)

theorem paired_length (x : Word) : (pairNames x).length = x.length :=
  lift_length (lift_length exchange_length) x

theorem paired_twice : Function.Involutive pairNames :=
  lift_twice (lift_length exchange_length) (lift_twice exchange_length exchange_twice)

theorem paired_fixed (x : Word) : pairNames x = x ↔ packed (packed bare) x = true := by
  simp only [pairNames,lift_fixed,packed_true,exchange_fixed]

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
