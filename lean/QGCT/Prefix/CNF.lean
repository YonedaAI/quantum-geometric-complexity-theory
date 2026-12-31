module

public import QGCT.Prefix.Limits
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# A concrete bit-string verifier with one witness bit per input bit
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Cslib.Logic.PL Turing.MultiTapeTM

theorem parts (w : List Bool) : (frames w).length ≤ w.length := by
  fun_induction frames w with
  | case1 => simp
  | case2 w h ih =>
    have := length_dropDelimited_lt h
    rw [List.length_cons]
    omega

theorem sizes (w : List Bool) :
    2 * ((frames w).map List.length).sum ≤ w.length := by
  fun_induction frames w with
  | case1 => simp
  | case2 w _ ih =>
    have := length_undelimit_add_dropDelimited_le w
    rw [List.map_cons,List.sum_cons]
    omega

theorem decoded (w : List Bool) :
    2 * (cnfDecoder.decode w).vars.length ≤ w.length := by
  rw [CNF.length_vars]
  apply le_trans _ (sizes w)
  apply Nat.mul_le_mul_left
  change (((frames w).map _).map List.length).sum ≤ _
  rw [List.map_map]
  exact List.sum_le_sum (fun x _ => by
    change ((frames x).map _).length ≤ x.length
    rw [List.length_map]
    exact parts x)

def concrete : Description where
  length := Polynomial.X
  check x := SAT.verifier (cnfDecoder.decode x.1,x.2)
  efficient := by
    apply SAT.computableInPolyTime_verifier.comp
      (g:=fun p : List Bool × List Bool => (cnfDecoder.decode p.1,p.2))
    fun_prop

theorem concrete_eq : concrete.language = cnfDecoder.decode ⁻¹' SAT := by
  ext x
  rw [Description.accepts]
  change (∃ w : List Bool, w.length = Polynomial.X.eval x.length ∧
    SAT.verifier (cnfDecoder.decode x,w) = true) ↔ cnfDecoder.decode x ∈ SAT
  rw [Polynomial.eval_X]
  constructor
  · rintro ⟨w,_,hw⟩
    exact ⟨_,hw⟩
  rintro ⟨τ,hτ⟩
  let φ := cnfDecoder.decode x
  have hx : φ.vars.length ≤ x.length := by
    have : 2 * φ.vars.length ≤ x.length := decoded x
    omega
  refine ⟨φ.vars.map τ ++ List.replicate (x.length - φ.vars.length) false,?_,?_⟩
  · rw [List.length_append,List.length_map,List.length_replicate,Nat.add_sub_of_le hx]
  exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map_append φ τ _ hv).trans hτ
end QGCT.Prefix
