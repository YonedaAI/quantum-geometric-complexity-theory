module

public import QGCT.Cycles.SatCloudRobust

/-!
# Canonical two-literal parity panels

Each raw input bit selects one or the other sign on the next state.
Adjacent states recover the bit from any accepting assignment, so the
verifier rows remain disjoint without separate data pins.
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


namespace PolynomialPanel

namespace Compact

def step (d i : ℕ) (b : Bool) : CNF ℕ :=
  [[(parity d i,true),(parity d (i+1),b)],
    [(parity d i,false),(parity d (i+1),!b)]]

theorem step_eval (τ : ℕ → Bool) (d i : ℕ) (b : Bool) :
    CNF.eval τ (step d i b) = true ↔ τ (parity d (i+1)) = (τ (parity d i) ^^ b) := by
  simp only [step,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk]
  cases τ (parity d i) <;> cases τ (parity d (i+1)) <;> cases b <;> decide

def links (u : BitString d) := series (fun i => step d i.val (u i))
def ends (d : ℕ) := atom (parity d 0) false ++ atom (parity d d) true
def matrixWord (p q : ℕ) (u : BitString d) :=
  encCNF (ends d ++ filler p q) ++ encCNF (links u)

theorem matrix_decode (u : BitString d) :
    cnfDecoder.decode (matrixWord p q u) = (ends d ++ filler p q) ++ links u := by
  rw [matrixWord,← concat,cnfDecoder.decode_enc]

theorem constraints (τ : ℕ → Bool) (u : BitString d) :
    CNF.eval τ (links u) = true ↔ ∀ i : Fin d,
      τ (parity d (i.val+1)) = (τ (parity d i.val) ^^ u i) := by
  simp only [links,eval_series,step_eval]

theorem matrix_truth (u : BitString d) :
    matrixWord p q u ∈ sat.language ↔ bitParity u = true := by
  rw [sat_language]
  change cnfDecoder.decode _ ∈ SAT ↔ _
  rw [matrix_decode,mem_SAT]
  let x : BitString d := fun _ => true
  have hl : partialParity x u d = bitParity u := by
    rw [last]
    simp [x,bitParity,dotProduct,Bool.mul_eq_and]
  have hs (i : Fin d) : partialParity x u (i.val+1) =
      (partialParity x u i.val ^^ u i) := by simpa [x] using next x u i
  simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true_iff,ends,eval_atom,constraints]
  constructor
  · rintro ⟨τ,⟨⟨h₀,h₁⟩,_⟩,ht⟩
    have he (i : ℕ) (hi : i ≤ d) : τ (parity d i) = partialParity x u i := by
      induction i with
      | zero => exact h₀.trans (init x u).symm
      | succ i ih =>
        let j : Fin d := ⟨i,hi⟩
        rw [ht j,hs j,show τ (parity d j.val) = _ from ih (by omega)]
    exact hl.symm.trans ((he d le_rfl).symm.trans h₁)
  intro h
  refine ⟨assign x u,⟨⟨by simp, (at_parity x u d).trans (hl.trans h)⟩,?_⟩,?_⟩
  · rw [filler,CNF.eval_append,Bool.and_eq_true,eval_series]
    exact ⟨QGCT.Catalog.Split.eval_pad _ (at_small _ _ (by decide)) _,fun _ =>
      (eval_atom ..).mpr (at_small _ _ (by decide))⟩
  intro i
  rw [at_parity,at_parity,hs]

theorem orthogonal (d n p q : ℕ) :
    Orthogonal (fun u : BitString d => matrixWord p q u) n := by
  intro u v w hu hv
  let A (z : BitString d) := SAT.assignment (cnfDecoder.decode (matrixWord p q z)) (List.ofFn w)
  have read (z : BitString d) (hz : Relay.row n (matrixWord p q z) w = true) (i : Fin d) :
      A z (parity d (i.val+1)) = (A z (parity d i.val) ^^ z i) := by
    have he : CNF.eval (A z) (cnfDecoder.decode (matrixWord p q z)) = true := hz
    rw [matrix_decode,CNF.eval_append,Bool.and_eq_true,constraints] at he
    exact he.2 i
  have hs : (links u).vars = (links v).vars := series_vars (fun _ => rfl)
  have hj (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
  have he : A u = A v := by
    funext i
    simp only [A,SAT.assignment,matrix_decode,hj,hs]
  ext i
  have hh := read u hu i
  rw [he,read v hv i] at hh
  exact (Bool.xor_right_inj.mp hh).symm


def scale (d : ℕ) := 32*raw d+42
def bill (d : ℕ) := 2*unitSize d+d*scale d

theorem step_length (i : Fin d) (b : Bool) :
    (encCNF (step d i.val b)).length = scale d := by
  have h₁ := state_length i.isLt.le
  have h₂ := state_length (i := i.val+1) (show i.val+1 ≤ d from i.isLt)
  simp only [Encoding.encNat_apply] at h₁ h₂
  simp [encCNF,step,h₁,h₂,scale]
  ring

theorem matrix_length (u : BitString d) :
    (matrixWord p q u).length = bill d + gapLength p q := by
  rw [matrixWord,concat,ends,concat,links,List.length_append,List.length_append,
    List.length_append,series_length _ (fun i => step_length i (u i)),
    atom_length,atom_length,state_length (Nat.zero_le _),state_length le_rfl,filler_length]
  unfold bill unitSize
  ring

theorem layout (d p q : ℕ) (hd : 0 < d) :
    Layout (fun u : BitString d => matrixWord p q u) := by
  cases d with
  | zero => omega
  | succ d =>
    let A := encCNF (ends (d+1) ++ filler p q)
    refine append_layout (constant_layout A d) ?_ (n := A.length) (fun _ => rfl)
    exact series_layout (fun u i => step (d+1) i.val (u i))
      (fun i => ⟨i,fun x y he => congrArg (step _ _) he⟩)
      (fun u i => step_length i (u i))

end Compact

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
