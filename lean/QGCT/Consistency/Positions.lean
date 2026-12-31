module

public import QGCT.Consistency.Charge

/-!
# Realizing parity on a pair of raw binary positions

The interval size is the number of actual queried positions in
the unrestricted circuit input. Auxiliary bits on either side
need not be fixed uniformly over all pairs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


open Function

def fill (x y z : Word) (a b : Bool) : Word := x ++ a :: (y ++ b :: z)

def Reads (f : Word → Bool) (m i j : ℕ) :=
  ∃ x y z : Word, x.length = i ∧ i+1+y.length = j ∧ j+1+z.length = m ∧
    ∃ e : Bool, ∀ a b : Bool, f (fill x y z a b) = (a ^^ b ^^ e)

theorem filled (x y z : Word) (a b : Bool) :
    (fill x y z a b).length = x.length+1+y.length+1+z.length := by
  simp [fill]
  omega

private theorem change_word (w : BitString n) (i : Fin n) (a : Bool) :
    List.ofFn (update w i a) = (List.ofFn w).set i.val a := by
  apply List.ext_getElem (by simp)
  intro j hj _
  have h : j < n := by simpa using hj
  by_cases he : i.val = j
  · subst j
    simp
  have hh : (⟨j,h⟩ : Fin n) ≠ i := fun eq => he (congrArg Fin.val eq.symm)
  simp [he,hh]

theorem position {i l : Fin m} (h : Reads f m i.val l.val) :
    Exposes ((Master.language f).slice m) i l := by
  obtain ⟨x,y,z,hx,hy,hz,e,he⟩ := h
  let w := fill x y z false false
  have hw : w.length = m := by rw [filled]; omega
  let ρ : BitString m := fun k => w.get (k.cast hw.symm)
  have hρ : List.ofFn ρ = w := by
    apply List.ext_getElem (by simp [hw])
    intro j hj _
    simp [ρ]
  refine ⟨ρ,e,fun a b => ?_⟩
  have hh : List.ofFn (update (update ρ i a) l b) = fill x y z a b := by
    rw [change_word,change_word,hρ]
    unfold w fill
    rw [List.set_append_right _ _ hx.le,←hx,Nat.sub_self,List.set_cons_zero]
    rw [List.set_append_right _ _ (by omega : x.length ≤ l.val),
      show l.val-x.length = y.length+1 by omega,
      List.set_cons_succ,List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero]
  apply Bool.eq_iff_iff.mpr
  rw [Language.slice,decide_eq_true_eq,hh,←he]
  rfl

theorem interval {p q : ℕ}
    (h : ∀ i l, p ≤ i → i < l → l+1+q ≤ m → Reads f m i l) :
    2*(m-p-q) - 2 ≤ Centered.excess (Master.language f) m := by
  let place : Fin (m-p-q) → Fin m := fun i => ⟨p+i.val,by omega⟩
  let s := univ.image place
  have hs : s.card = m-p-q := by
    rw [show s = univ.image place by rfl,card_image_of_injective,card_fin]
    intro i l hh
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hh))
  rw [Centered.excess_eq,←hs]
  apply lower
  intro i hi l hl hil
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hl
  exact position (h _ _ (Nat.le_add_right _ _) hil (by simp only [place]; omega))

end Window

end Locks

end QGCT.Consistency
