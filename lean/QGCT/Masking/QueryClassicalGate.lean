module

public import QGCT.Masking.QueryClassicalLaw

/-!
# A reversible bit-oracle realization of a deterministic policy

After a read swap the target with the fresh transcript cell, then
advance the address using the updated transcript. Both permutations
act on the full basis. Extra queries can be ignored at the end.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum
open Cslib.Quantum (ket norm_ket measureProb_ket)
open scoped Classical

namespace Coherent.ClassicalPath

open Cycles (Policy GateCap)

variable {n d t : ℕ}

abbrev Place (n d : ℕ) := (BitString n × BitString d) × Bool

def atTime (P : Policy n d) (y : BitString d) (r : ℕ) :=
  if h : r < d then P.addr y ⟨r,h⟩ else origin n

def record (y : BitString d) (r : ℕ) : BitString d :=
  fun i => if i.val < r then y i else false

theorem atTime_eq (P : Policy n d) (y : BitString d) {r s : ℕ} (h : r ≤ s) :
    atTime P (record y s) r = atTime P y r := by
  unfold atTime
  split_ifs
  · apply P.past
    intro j hj
    exact ite_eq_left (lt_of_lt_of_le (show j.val < r from hj) h)
  rfl

theorem record_full (y : BitString d) (h : d ≤ t) : record y t = y :=
  funext fun i => ite_eq_left (i.isLt.trans_le h)

theorem record_step (y : BitString d) (i : Fin d) :
    Function.update (record y i.val) i (y i) = record y (i.val+1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [record]
  rw [Function.update_of_ne h]
  simp [record,show j.val < i.val+1 ↔ j.val < i.val by omega]

def store (i : Fin d) : Equiv.Perm (Place n d) where
  toFun u := ((u.1.1, Function.update u.1.2 i u.2), u.1.2 i)
  invFun u := ((u.1.1, Function.update u.1.2 i u.2), u.1.2 i)
  left_inv := by rintro ⟨⟨x,y⟩,b⟩; simp [Function.update_idem]
  right_inv := by rintro ⟨⟨x,y⟩,b⟩; simp [Function.update_idem]

def advance (P : Policy n d) (r : ℕ) : Equiv.Perm (Place n d) where
  toFun u := ((Equiv.swap (atTime P u.1.2 r) (atTime P u.1.2 (r+1)) u.1.1,u.1.2),u.2)
  invFun u := ((Equiv.swap (atTime P u.1.2 r) (atTime P u.1.2 (r+1)) u.1.1,u.1.2),u.2)
  left_inv := by rintro ⟨⟨x,y⟩,b⟩; simp
  right_inv := by rintro ⟨⟨x,y⟩,b⟩; simp

def step (P : Policy n d) (r : ℕ) : Equiv.Perm (Place n d) :=
  if h : r < d then (store ⟨r,h⟩).trans (advance P r) else Equiv.refl _

def action (P : Policy n d) : Gates n (BitString d) := fun r =>
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (step P r)

def start (P : Policy n d) : Space n (BitString d) :=
  ket ((atTime P (origin d) 0,origin d),false)

def run (P : Policy n d) (u : BooleanFunction n) (r : ℕ) :=
  queryRun (start P) (action P) (bitOracle _ u) r

theorem next (P : Policy n d) (u : BooleanFunction n) (r : ℕ)
    (x : BitString n) (y : BitString d) (b : Bool) :
    action P r (bitOracle _ u (ket ((x,y),b))) =
      ket (step P r ((x,y),b ^^ u x)) := by
  rw [bitOracle,flagUnitary,ket,EuclideanSpace.piLpCongrLeft_single,action,
    EuclideanSpace.piLpCongrLeft_single]
  rfl

theorem trajectory {P : Policy n d} {u : BooleanFunction n} {y : BitString d}
    (h : P.consistent u y) (r : ℕ) :
    ∃ b, run P u r = ket ((atTime P y r,record y r),b) ∧ (r ≤ d → b = false) := by
  induction r with
  | zero =>
    have he : record y 0 = origin d := by funext; simp [record,origin]
    refine ⟨false,?_,fun _ => rfl⟩
    rw [run,queryRun,start,← he,atTime_eq P y (le_refl _)]
  | succ r ih =>
    obtain ⟨b,hb,hh⟩ := ih
    rw [run,queryRun,show queryRun (start P) (action P) (bitOracle _ u) r = _ from hb,next]
    by_cases hr : r < d
    · let i : Fin d := ⟨r,hr⟩
      have hu : u (atTime P y r) = y i := by rw [atTime,dite_eq_left hr]; exact h i
      have he : record y r i = false := by simp [record,i]
      refine ⟨false,?_,fun _ => rfl⟩
      rw [hh hr.le,Bool.false_xor,hu,step,dite_eq_left hr,Equiv.trans_apply]
      change ket (advance P r ((atTime P y r,Function.update (record y i.val) i (y i)),
        record y r i)) = _
      rw [he,record_step]
      simp only [advance,Equiv.coe_fn_mk,show i.val = r from rfl,
        atTime_eq P y (Nat.le_succ r),atTime_eq P y (le_refl (r+1)),Equiv.swap_apply_left]
    refine ⟨b ^^ u (atTime P y r),?_,by omega⟩
    simp [step,hr,atTime,show ¬r+1 < d by omega,record_full y (by omega : d ≤ r),
      record_full y (by omega : d ≤ r+1)]

end Coherent.ClassicalPath

end QGCT.Masking
