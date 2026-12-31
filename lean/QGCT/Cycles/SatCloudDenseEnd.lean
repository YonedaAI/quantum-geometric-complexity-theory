module

public import QGCT.Cycles.SatCloudComplete

/-!
# Every feasible prefix has a dense satisfying completion

A completed prefix of length L+34 consumes only its own distinct
addresses in the witness. Tautological padding leaves the remaining
candidate bits free, even when it contains additional variables.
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

variable {x : Word}

theorem dense_budget {U : Word} (ha : Aligned U) (hp : U ∈ sat.language)
    {y : Word} (hy : ∀ τ, CNF.eval τ (formula y) = true)
    (hl : (U ++ y).length = n) :
    U ++ y ∈ sat.language ∧ 2^n ≤ Fintype.card (Accepted (U ++ y) n) * 2^(distinct U) := by
  have he (τ : ℕ → Bool) : CNF.eval τ (formula (U ++ y)) = CNF.eval τ (formula U) := by
    rw [aligned_formula ha,CNF.eval_append,hy,Bool.and_true]
  obtain ⟨τ,hτ⟩ := (semantics _).mp hp
  have ht : U ++ y ∈ sat.language := (semantics _).mpr ⟨τ,(he τ).trans hτ⟩
  obtain ⟨w,hw⟩ := (row_iff hl).mp ht
  let S := (formula U).vars.toFinset
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hh (v : ℕ) (hv : v ∈ S) : v ∈ (formula (U ++ y)).vars := by
    have ha' (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
    rw [aligned_formula ha,ha']
    exact List.mem_append_left _ (List.mem_toFinset.mp hv)
  let idx : Fin S.card → Fin n := fun i => coord hl (hh _ (e i).property)
  refine ⟨ht,Certificate.budget (w := w) ⟨idx,?_⟩⟩
  intro v hv
  let read (a : BitString n) := SAT.assignment (formula (U ++ y)) (List.ofFn a)
  change CNF.eval (read w) (formula (U ++ y)) = true at hw
  change CNF.eval (read v) (formula (U ++ y)) = true
  rw [he] at hw ⊢
  refine (CNF.eval_congr (τ := read w) ?_).trans hw
  intro j hj
  let u : S := ⟨j,List.mem_toFinset.mpr hj⟩
  have hm : j ∈ (formula (U ++ y)).vars := hh _ u.property
  unfold read
  rw [assignment_coord hl hm,assignment_coord hl hm]
  have hk := hv (e.symm u)
  unfold idx at hk
  rw [e.apply_symm_apply] at hk
  exact hk

def limit (L a : ℕ) := ceiling (L+34) a

theorem dense_end {P : Word} (hp : P ++ x ∈ sat.language) (hm : 46 ≤ m) (a : ℕ) :
    ∃ y : Word, y.length = m ∧ P ++ y ∈ sat.language ∧
      2^(P.length+m) ≤ Fintype.card (Accepted (P ++ y) (P.length+m)) * 2^(limit P.length a) := by
  obtain ⟨U,hu,ha,hh⟩ := complete hp
  let v := tailWord (m-(U.length+12))
  have hv : (U ++ v).length = m := by rw [List.length_append,show v = _ from rfl,tail_length];omega
  have hl : ((P ++ U) ++ v).length = P.length+m := by
    rw [List.append_assoc,List.length_append,hv]
  obtain ⟨he,ht⟩ := dense_budget ha hh (tail_eval _) hl
  refine ⟨U ++ v,hv,by rwa [← List.append_assoc],?_⟩
  rw [← List.append_assoc]
  refine ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    ((distinct_le (P ++ U) a).trans ?_)))
  unfold limit ceiling
  rw [List.length_append]
  exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
