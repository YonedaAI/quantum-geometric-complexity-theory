module

public import QGCT.Cycles.SatCloudAny

/-!
# Parity on all raw words and on an unfinished frame

A continuation remembers the payload already present in the first
frame. Two further bits either close that frame on the first bit,
or contribute one more payload bit. The single-bit boundary term
vanishes because both endings produce the same frame.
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

def total (n : ℕ) (g : Word → Bool) := ∑ u : BitString n, g (List.ofFn u)

theorem total_zero (g : Word → Bool) : total 0 g = g [] := by simp [total,BitString]

theorem total_add (n : ℕ) (g h : Word → Bool) :
    total n (fun x => g x + h x) = total n g + total n h := by simp [total,sum_add_distrib]

theorem total_mul_left (n : ℕ) (a : Bool) (g : Word → Bool) :
    total n (fun x => a * g x) = a * total n g := by simp [total,mul_sum]

theorem total_mul_right (n : ℕ) (g : Word → Bool) (a : Bool) :
    total n (fun x => g x * a) = total n g * a := by simp [total,sum_mul]

theorem total_cons (n : ℕ) (g : Word → Bool) :
    total (n+1) g = total n (fun x => g (false::x)) + total n (fun x => g (true::x)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [total,← e.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp [e,total,BitString,List.ofFn_succ]

theorem total_snoc (n : ℕ) (g : Word → Bool) :
    total (n+1) g = total n (fun x => g (x++[false])) + total n (fun x => g (x++[true])) := by
  induction n generalizing g with
  | zero => rw [total_cons,total_zero,total_zero,total_zero,total_zero];rfl
  | succ n ih =>
    rw [total_cons,ih,ih,total_cons n,total_cons n]
    simp only [List.cons_append]
    ac_rfl

theorem total_constant (n : ℕ) (a : Bool) : total (n+1) (fun _ => a) = 0 := by
  rw [total_cons,BooleanRing.add_self]

def packed (g : Word → Bool) (x : Word) := ((frames x).map g).prod

def front (g : Word → Bool) (w x : Word) :=
  g (w ++ undelimit x) * packed g (dropDelimited x)

def stream (g : Word → Bool) (n : ℕ) := total n (packed g)
def pending (g : Word → Bool) (l n : ℕ) := total l fun w => total n (front g w)

theorem stream_zero (g : Word → Bool) : stream g 0 = 1 := by
  rw [stream,total_zero,packed,frames_nil,List.map_nil,List.prod_nil]

theorem stream_succ (g : Word → Bool) (n : ℕ) :
    stream g (n+1) = pending g 0 (n+1) := by
  rw [stream,pending,total_zero]
  simp only [total]
  refine sum_congr rfl fun u _ => ?_
  rw [front,List.nil_append,packed,packed,frames_of_ne_nil (by simp),
    List.map_cons,List.prod_cons]

theorem pending_zero (g : Word → Bool) (l : ℕ) : pending g l 0 = total l g := by
  simp only [pending,total_zero,front,undelimit_nil,List.append_nil,dropDelimited_nil,packed,
    frames_nil,List.map_nil,List.prod_nil,mul_one]

theorem pending_one (g : Word → Bool) (l : ℕ) : pending g l 1 = 0 := by
  simp only [pending,total_cons,total_zero,front,undelimit_true_nil,undelimit_false_cons,
    dropDelimited_true_nil,dropDelimited_false_cons,BooleanRing.add_self]
  simp [total]

theorem pending_step (g : Word → Bool) (l n : ℕ) :
    pending g l (n+2) = total l g * stream g (n+1) + pending g (l+1) n := by
  have he (w : Word) : total (n+2) (front g w) = g w * stream g (n+1) +
      (total n (front g (w++[false])) + total n (front g (w++[true]))) := by
    rw [total_cons,total_cons n (fun x => front g w (true::x))]
    unfold front
    simp only [undelimit_false_cons,dropDelimited_false_cons,List.append_nil,
      undelimit_true_cons_cons,dropDelimited_true_cons_cons,List.append_assoc,
      List.cons_append,List.nil_append,total_mul_left,stream]
  rw [pending,pending,total_snoc l]
  simp only [he,total_add,total_mul_right]

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
