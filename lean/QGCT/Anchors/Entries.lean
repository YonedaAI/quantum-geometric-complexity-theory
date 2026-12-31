module

public import QGCT.Anchors.Formula

/-!
# One common assignment map and a permanent binary record
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

theorem bits_list (v : BitString d) : fixedBits v =
    List.ofFn (fun i : Fin d => [(data d i,v i),(parity d 0,true)]) := by
  unfold fixedBits series pin
  rw [show (List.ofFn fun i : Fin d => [[(data d i,v i),(parity d 0,true)]]) =
      (List.ofFn fun i : Fin d => [(data d i,v i),(parity d 0,true)]).map
        (fun C => [C]) by rw [List.map_ofFn];rfl]
  generalize List.ofFn (fun i : Fin d => [(data d i,v i),(parity d 0,true)]) = a
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem permanent {u v : BitString d} {φ ψ : Formula}
    (h : encCNF (header u ++ φ) = encCNF (header v ++ ψ)) : u = v := by
  have he := congrArg cnfDecoder.decode h
  simp only [cnfDecoder.decode_enc,header,bits_list,List.append_assoc] at he
  have hu := List.append_inj_left he (by simp)
  funext i
  exact (Prod.mk.inj (List.cons.inj (congrFun (List.ofFn_injective hu) i)).1).2

theorem fixed_vars (u v : BitString d) :
    (header u ++ links d).vars = (header v ++ links d).vars := by
  have hh : (fixedBits u).vars = (fixedBits v).vars := series_vars (fun _ => rfl)
  have ha (A B : Formula) : (A ++ B).vars = A.vars ++ B.vars := by simp [CNF.vars]
  simp only [header,ha,hh]

theorem reads {v : BitString d} {w : BitString n}
    (h : Relay.row n (source v) w = true) (i : Fin d) :
    SAT.assignment (header v ++ links d) (List.ofFn w) (data d i.val) = v i := by
  change CNF.eval (SAT.assignment (cnfDecoder.decode (source v)) (List.ofFn w))
    (cnfDecoder.decode (source v)) = true at h
  rw [source,cnfDecoder.decode_enc,eval_source] at h
  exact (eval_atom ..).mp ((eval_series ..).mp h.2 i)

theorem orthogonal {u v : BitString d} {w : BitString n}
    (hu : Relay.row n (source u) w = true) (hv : Relay.row n (source v) w = true) :
    u = v := by
  ext i
  rw [←reads hu i,←reads hv i,SAT.assignment,SAT.assignment,fixed_vars u v]
end QGCT.Anchors
