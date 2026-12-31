module

public import QGCT.Swap.Assisted
public import QGCT.Cycles.SatCloudConcentration

/-!
# Disjoint SAT verifier supports even when both factors vary
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

def extend (b : Bool) (x : BitString d) : BitString (d+1) := Fin.cons b x
def width (d p q : ℕ) := length (d+1) p q
def test (p q : ℕ) (b : Bool) (x y : BitString d) :=
  panel p q (extend b x) (extend true y)

theorem size (b : Bool) (x y : BitString d) :
    (test p q b x y).length = width d p q := panel_length ..

theorem value (b : Bool) (x y : BitString d) :
    test p q b x y ∈ sat.language ↔ (b ^^ (x ⬝ᵥ y)) = true := by
  rw [test,panel_truth,dotProduct,Fin.sum_univ_succ]
  simp [extend,Bool.add_eq_xor,Bool.mul_eq_and,dotProduct]

theorem same_names (x y u v : BitString d) :
    (cnfDecoder.decode (panel p q x y)).vars =
      (cnfDecoder.decode (panel p q u v)).vars := by
  have ha (A B : CNF ℕ) : (A ++ B).vars = A.vars ++ B.vars := by simp [CNF.vars]
  have hb : (series fun i : Fin d => link d i.val (x i)).vars =
      (series fun i : Fin d => link d i.val (u i)).vars := series_vars (fun _ => rfl)
  have he : (entries y).vars = (entries v).vars := series_vars (fun _ => rfl)
  simp only [panel_decode,chain,ha,hb,he]

theorem exclusive {x y u v : BitString d} {a b : Bool} {w : BitString n}
    (hx : row n (test p q a x y) w = true) (hu : row n (test p q b u v) w = true) :
    y = v := by
  have hy := panel_read hx
  have hv := panel_read hu
  ext i
  have hh := (hy i.succ).symm
  rw [SAT.assignment,same_names _ _ (extend b u) (extend true v)] at hh
  exact hh.trans (hv i.succ)

theorem plus (y : BitString d) : test p q true 0 y ∈ sat.language := by
  rw [value,zero_dotProduct]
  decide
theorem minus (y : BitString d) : test p q false 0 y ∉ sat.language := by
  rw [value,zero_dotProduct]
  decide
end QGCT.Walsh
