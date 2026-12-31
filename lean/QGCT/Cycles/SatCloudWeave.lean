module

public import QGCT.Cycles.SatCloudCenterPrice
public import QGCT.Catalog.SATJoin

/-!
# Mixing whole raw words at an arbitrary coordinate cut

The weave operation keeps selected bits of the first word and the
remaining bits of the second. It commutes with the eight-bit cell
encoding after pulling back the mask to the payload positions.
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

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Layout
open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}

variable {σ : Equiv.Perm (Fin n)}

open QGCT.Catalog.Split (cells cells_length)

def weave (s : ℕ → Bool) : Word → Word → Word
  | x::xs,y::ys => (if s 0 then x else y) :: weave (fun i => s (i+1)) xs ys
  | _,_ => []

theorem weave_self (s : ℕ → Bool) (x : Word) : weave s x x = x := by
  induction x generalizing s with
  | nil => rfl
  | cons x xs ih => simp [weave,ih]

theorem weave_append (s : ℕ → Bool) (h : x.length = y.length) (u v : Word) :
    weave s (x ++ u) (y ++ v) =
      weave s x y ++ weave (fun i => s (x.length+i)) u v := by
  induction x generalizing y s with
  | nil =>
    have hy := List.eq_nil_of_length_eq_zero (show y.length = 0 from h.symm)
    subst y
    simp [weave]
  | cons x xs ih =>
    cases y with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.cons_append,weave,ih _ h,List.length_cons]
      simp [Nat.add_assoc,Nat.add_comm]

theorem weave_ofFn (s : ℕ → Bool) (x y : BitString n) :
    weave s (List.ofFn x) (List.ofFn y) = List.ofFn
      (fun i : Fin n => if s i.val then x i else y i) := by
  induction n generalizing s with
  | zero => simp [weave]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,weave,ih]
    rfl

theorem weave_cells (s : ℕ → Bool) (h : x.length = y.length) :
    weave s (cells x) (cells y) = cells (weave (fun i => s (8*i+7)) x y) := by
  induction x generalizing y s with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero (show y.length = 0 from h.symm)
    rfl
  | cons x xs ih =>
    cases y with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have head (b : Bool) (l : Word) :
          cells (b::l) = [true,true,true,true,true,true,true,b] ++ cells l := rfl
      rw [head,head,weave_append _ (by rfl),ih _ h]
      simp only [weave,List.length_cons,List.length_nil,ite_self,head]
      simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]


def place (σ : Equiv.Perm (Fin n)) (i : ℕ) :=
  if h : i < n then (σ ⟨i,h⟩).val else i

theorem place_lt (σ : Equiv.Perm (Fin n)) (hi : a < n) : place σ a < n := by
  rw [place,dite_eq_left hi]
  exact (σ _).isLt

theorem place_inj (σ : Equiv.Perm (Fin n)) : Function.Injective (place σ) := by
  intro i j h
  by_cases hi : i < n <;> by_cases hj : j < n
  · simp only [place,dite_eq_left hi,dite_eq_left hj] at h
    exact congrArg Fin.val (σ.injective (Fin.ext h))
  · have he := place_lt σ hi
    rw [h,place,dite_eq_right hj] at he
    omega
  · have he := place_lt σ hj
    rw [← h,place,dite_eq_right hi] at he
    omega
  simp only [place,dite_eq_right hi,dite_eq_right hj] at h
  exact h

def read (σ : Equiv.Perm (Fin n)) (x : Word) :=
  List.ofFn fun i => x.getD (σ i).val false

def ordered (f : Word → Bool) (σ : Equiv.Perm (Fin n)) := f ∘ read σ

def side (σ : Equiv.Perm (Fin n)) (k i : ℕ) := decide (place σ i < k)

theorem read_length (σ : Equiv.Perm (Fin n)) (x : Word) : (read σ x).length = n :=
  List.length_ofFn

theorem unpermute (σ : Equiv.Perm (Fin n)) (x : BitString n) (i : Fin n) :
    (read σ.symm (List.ofFn x)).getD (σ i).val false = x i := by
  unfold read
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn];exact (σ i).isLt),List.getElem_ofFn]
  simp only [Fin.eta,Equiv.symm_apply_apply]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn]

theorem cut_get {i : ℕ} (hx : x.length = n) (hy : y.length = n) (hk : k ≤ n) (hi : i < n) :
    (x.take k ++ y.drop k).getD i false = if i < k then x.getD i false else y.getD i false := by
  have he : (x.take k).length = k := by simp [hx,min_eq_left hk]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append,he,List.length_drop,hy];omega)]
  split
  · rw [List.getElem_append_left (by omega),List.getElem_take,List.getD_eq_getElem _ _ (by omega)]
  rw [List.getElem_append_right (by omega),List.getElem_drop,List.getD_eq_getElem _ _ (by omega)]
  congr 1
  omega

theorem weave_read (σ : Equiv.Perm (Fin n)) (hx : x.length = n) (hy : y.length = n)
    (hk : k ≤ n) :
    read σ ((read σ.symm x).take k ++ (read σ.symm y).drop k) = weave (side σ k) x y := by
  obtain ⟨u,rfl⟩ := QGCT.Catalog.Split.words hx
  obtain ⟨v,rfl⟩ := QGCT.Catalog.Split.words hy
  rw [weave_ofFn,read]
  apply congrArg List.ofFn
  funext i
  rw [cut_get (read_length ..) (read_length ..) hk (σ i).isLt,unpermute,unpermute]
  simp [side,place,i.isLt]

end Layout

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
