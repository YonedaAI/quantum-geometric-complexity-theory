module

public import QGCT.Relay.Dichotomy
public import QGCT.Catalog.SATParityScale

/-!
# A family of canonical SAT instances with disjoint witness supports

The inner-product panel specializes to parity. Its final unit clauses
fix independent bits in the actual CSLib witness assignment.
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

def panel (p q : ℕ) (x y : BitString d) := word p q x y

theorem panel_length (x y : BitString d) : (panel p q x y).length = length d p q :=
  word_length x y

theorem panel_truth (x y : BitString d) : panel p q x y ∈ sat.language ↔ x ⬝ᵥ y = true :=
  word_sat p q x y

theorem panel_decode (x y : BitString d) :
    cnfDecoder.decode (panel p q x y) = chain x ++ filler p q ++ entries y := by
  rw [panel,QGCT.Catalog.Split.Parity.word,← concat,← concat,cnfDecoder.decode_enc]

theorem series_vars {g h : Fin d → CNF ℕ} (hv : ∀ i, (g i).vars = (h i).vars) :
    (series g).vars = (series h).vars := by
  induction d with
  | zero => simp [series]
  | succ d ih =>
    have step (f : Fin (d+1) → CNF ℕ) :
        (series f).vars = (f 0).vars ++ (series (fun i => f i.succ)).vars := by
      simp [series,List.ofFn_succ,CNF.vars]
    rw [step,step h,hv,ih (fun i => hv i.succ)]

theorem stable_vars (x y z : BitString d) :
    (cnfDecoder.decode (panel p q x y)).vars =
      (cnfDecoder.decode (panel p q x z)).vars := by
  rw [panel_decode,panel_decode]
  have hh : (entries y).vars = (entries z).vars := series_vars (fun _ => rfl)
  have ha (A B : CNF ℕ) : (A ++ B).vars = A.vars ++ B.vars := by simp [CNF.vars]
  rw [ha,ha _ (entries z),hh]

theorem panel_read {x y : BitString d} {w : BitString n}
    (h : row n (panel p q x y) w = true) (i : Fin d) :
    SAT.assignment (cnfDecoder.decode (panel p q x y)) (List.ofFn w) (data d i.val) = y i := by
  let τ := SAT.assignment (cnfDecoder.decode (panel p q x y)) (List.ofFn w)
  have he : CNF.eval τ (cnfDecoder.decode (panel p q x y)) = true := h
  rw [panel_decode,CNF.eval_append,Bool.and_eq_true] at he
  exact (eval_atom ..).mp ((eval_series ..).mp he.2 i)

theorem panel_disjoint {x y z : BitString d} {w : BitString n}
    (hy : row n (panel p q x y) w = true) (hz : row n (panel p q x z) w = true) : y = z := by
  ext i
  rw [← panel_read hy i,← panel_read hz i,SAT.assignment,SAT.assignment,stable_vars x y z]

def bitParity (y : BitString d) : Bool := ∑ i, y i

theorem parity_truth (y : BitString d) :
    panel p q (fun _ => true) y ∈ sat.language ↔ bitParity y = true := by
  rw [panel_truth,dotProduct]
  simp [bitParity,Bool.mul_eq_and]

def flip (i : Fin d) (y : BitString d) : BitString d :=
  fun j => if j = i then !(y j) else y j

theorem flip_twice (i : Fin d) : Function.Involutive (flip i) := by
  intro y
  funext j
  by_cases hj : j = i <;> simp [flip,hj]

theorem parity_flip (i : Fin d) (y : BitString d) : bitParity (flip i y) = !bitParity y := by
  rw [bitParity,bitParity,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ y (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, flip i y j = ∑ j ∈ univ.erase i, y j :=
    sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [he,flip,ite_eq_left rfl,Bool.add_eq_xor,Bool.add_eq_xor]
  cases y i <;> cases ∑ j ∈ univ.erase i, y j <;> rfl

theorem parity_append (u : BitString k) (v : BitString r) :
    bitParity (Fin.append u v) = (bitParity u ^^ bitParity v) := by
  simp only [bitParity,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Bool.add_eq_xor]

end CloudGeometry

end QGCT.Cycles
