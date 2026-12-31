module

public import QGCT.Swap.Layout

/-!
# Independent records for the single-swap tests
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

def region (v : BitString d) (x : Word) :=
  ∃ i, Anchors.Keeps (header v i) x

theorem in_region (v : BitString d) (i : ℕ) : region v (word v i) :=
  ⟨i,links d,by rw [word,split]⟩

theorem distinct {v u : BitString d} (hv : region v x) (hu : region u x) : v = u := by
  obtain ⟨i,φ,hv⟩ := hv
  obtain ⟨j,ψ,hu⟩ := hu
  have he := congrArg cnfDecoder.decode (hv.symm.trans hu)
  simp only [cnfDecoder.decode_enc,header,List.append_assoc] at he
  have ht := List.append_inj_right he (by
    simp [control,CNF.relabel,prefixForm,Triples.Front.head,stop])
  have hh := List.append_inj_left ht (by simp [fixed,Anchors.bits_list,CNF.relabel])
  simp only [fixed,CNF.relabel,Anchors.bits_list,List.map_ofFn] at hh
  funext k
  have hc := congrFun (List.ofFn_injective hh) k
  exact congrArg Prod.snd (List.cons.inj hc).1

theorem names (u v : BitString d) (i : ℕ) :
    (expand u i).vars = (expand v i).vars := by
  have hh : (Anchors.fixedBits u).vars = (Anchors.fixedBits v).vars :=
    series_vars (fun _ => rfl)
  have ha (A B : Formula) : (A ++ B).vars = A.vars ++ B.vars := by simp [CNF.vars]
  simp only [expand,CNF.vars_relabel,record,ha,hh]

theorem entry {v : BitString d} {w : BitString n} {i : ℕ}
    (h : Relay.row n (word v i) w = true) (j : Fin d) :
    SAT.assignment (expand v i) (List.ofFn w) (liftName (width d) (data d j)) = v j := by
  change CNF.eval (SAT.assignment (cnfDecoder.decode (word v i)) (List.ofFn w))
    (cnfDecoder.decode (word v i)) = true at h
  rw [word,cnfDecoder.decode_enc,expand,CNF.eval_relabel,record_iff] at h
  exact h.2.2.2.2.2.2.1 j

theorem orthogonal {u v : BitString d} {w : BitString n} {i : ℕ}
    (hu : Relay.row n (word u i) w = true)
    (hv : Relay.row n (word v i) w = true) : u = v := by
  funext j
  rw [← entry hu j,← entry hv j,SAT.assignment,SAT.assignment,names u v i]
end QGCT.Swap
