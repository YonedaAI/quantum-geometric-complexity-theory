module

public import QGCT.Masking.QueryVectorPairNetwork
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Extending binary relations to determinant certificates over an arbitrary field
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

namespace Cube

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def row (R : Type*) [Zero R] [One R] (x : I → Bool) : I → R :=
  fun i => if x i then 1 else 0

def point (i : I) : I → Bool := fun l => decide (l=i)

omit [Fintype I] in
theorem row_point (i : I) : row K (point i) = Pi.single i 1 := by
  funext j
  by_cases hj : j=i <;> simp [row,point,hj]

theorem span : Submodule.span K (Set.range (row K (I:=I))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun K I).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨point i,by rw [row_point,Pi.basisFun_apply]⟩

/-- Every coordinate unit outside the span of some cube rows can be
part of a basis of cube rows with all original rows in the complementary span. -/
theorem extension (S : Set (I → K)) (hS : S ⊆ Set.range (row K))
    (i : I) (hi : Pi.single i 1 ∉ Submodule.span K S) :
    ∃ (B : I → I → Bool) (a : I), let M := Matrix.of fun p => row K (B p)
      M.det ≠ 0 ∧ M a = Pi.single i 1 ∧
        S ⊆ Submodule.span K {x | ∃ b, b ≠ a ∧ M b = x} := by
  obtain ⟨A,hA,hs,ha⟩ := exists_linearIndependent K S
  have hx : Pi.single i 1 ∉ Submodule.span K A := by rwa [hs]
  change LinearIndepOn K id A at ha
  have hu := ha.id_insert hx
  have hsub : insert (Pi.single i 1) A ⊆ Set.range (row K) :=
    Set.insert_subset ⟨point i,row_point i⟩ (hA.trans hS)
  let U := hu.extend hsub
  have hU : LinearIndepOn K id U := hu.linearIndepOn_extend hsub
  have he : insert (Pi.single i 1) A ⊆ U := hu.subset_extend hsub
  have hl : U ⊆ Set.range (row K) := hu.extend_subset hsub
  have ht : Submodule.span K U = ⊤ := (hu.span_extend_eq_span hsub).trans span
  have : Finite U := (Set.finite_range _).subset hl
  let := Fintype.ofFinite U
  have hc : Fintype.card U = Fintype.card I := by
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq,← finrank_span_set_eq_ncard hU,ht,
      finrank_top,Module.finrank_pi]
  let e := Fintype.equivOfCardEq hc.symm
  let a := e.symm ⟨Pi.single i 1,he (Set.mem_insert _ _)⟩
  choose B hB using (fun p => hl (e p).property)
  let M := Matrix.of fun p => row K (B p)
  have hp (p : I) : M p = (e p).val := hB p
  have hm : M a = Pi.single i 1 := by rw [hp];simp [a]
  refine ⟨B,a,?_,hm,?_⟩
  · apply IsUnit.ne_zero
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
    have hf : M.row = fun p => (e p).val := funext hp
    rw [hf]
    exact hU.comp e e.injective
  refine (Submodule.subset_span (R:=K) (s:=S)).trans ?_
  rw [← hs]
  apply Submodule.span_mono
  intro x h
  obtain ⟨b,hb⟩ := e.surjective ⟨x,he (Set.mem_insert_of_mem _ h)⟩
  have hh : M b = x := by rw [hp,hb]
  refine ⟨b,?_,hh⟩
  rintro rfl
  apply hx
  rw [← hm,hh]
  exact Submodule.subset_span h

end Cube

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
