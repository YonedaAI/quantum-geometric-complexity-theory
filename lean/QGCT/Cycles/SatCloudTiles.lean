module

public import QGCT.Cycles.SatCloudRigid

/-!
# Independent raw positions in repeated short clauses

A fixed initial assignment on variables zero and one makes every
non-reference tile fail at its first occurrence, irrespective of its
suffix. The tiles may be inserted before any common payload.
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


open QGCT.Deletion (formula parse clause lit semantics)
variable {t : ℕ}

def adjust (u : BitString d) (a : ℕ) : BitString 8 :=
  fun i => if switches u (a+i.val) then aim i else !aim i

def tiles (u : BitString d) : ℕ → ℕ → Word
  | _, 0 => []
  | a, t+1 => tile (adjust u a) ++ tiles u (a+8) t

theorem tile_ofFn (z : BitString 8) : tile z = List.ofFn z ++ [false] := by
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl

theorem tile_layout (k a : ℕ) :
    Layout (fun u : BitString (k+1) => tile (adjust u a)) := by
  simp only [tile_ofFn]
  refine append_layout ?_ (constant_layout _ k) (n := 8) (fun u => List.length_ofFn)
  intro p
  obtain ⟨j,hj⟩ := switches_layout (k := k) (a+p)
  refine ⟨j,fun u v he => ?_⟩
  simp only [List.getElem?_ofFn]
  split
  · simp only [adjust,hj u v he]
  rfl

theorem tiles_length (u : BitString d) (a t : ℕ) :
    (tiles u a t).length = 9*t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [tiles,List.length_append,ih];simp [tile];omega

theorem tiles_layout (k a t : ℕ) :
    Layout (fun u : BitString (k+1) => tiles u a t) := by
  induction t generalizing a with
  | zero => exact constant_layout [] k
  | succ t ih => exact append_layout (tile_layout k a) (ih (a+8)) (n := 9) (fun _ => rfl)

theorem adjust_on (d a : ℕ) : adjust (on d) a = aim := by
  funext i
  simp [adjust,switches,on]

theorem adjusted_all {u : BitString d} {a : ℕ} (h : adjust u a = aim) (j : ℕ)
    (hl : a ≤ j) (hh : j < a+8) : switches u j = true := by
  let i : Fin 8 := ⟨j-a,by omega⟩
  have he := congrFun h i
  by_contra hn
  rw [adjust,show a+i.val = j from Nat.add_sub_of_le hl,ite_eq_right hn] at he
  exact (Bool.not_eq_self _).mp he

theorem tiles_check (u : BitString d) (a t : ℕ) (x : Word)
    (τ : ℕ → Bool) (h₀ : τ 0 = true) (h₁ : τ 1 = true)
    (he : CNF.eval τ (formula (tiles u a t ++ x)) = true) (j : ℕ)
    (hl : a ≤ j) (hh : j < a+8*t) : switches u j = true := by
  induction t generalizing a with
  | zero => omega
  | succ t ih =>
    rw [tiles,List.append_assoc,tile_check _ _ _ h₀ h₁] at he
    by_cases h : j < a+8
    · exact adjusted_all he.1 _ hl h
    exact ih (a+8) he.2 (by omega) (by omega)

theorem tiles_read (a d t : ℕ) (x : Word) :
    formula (tiles (on d) a t ++ x) =
      QGCT.Catalog.Split.pad t ++ formula x := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [tiles,adjust_on,List.append_assoc,tile_read,ih]
    simp [QGCT.Catalog.Split.pad,List.replicate_succ]


end CloudGeometry

end QGCT.Cycles
