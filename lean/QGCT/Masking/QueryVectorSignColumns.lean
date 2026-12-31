module

public import QGCT.Masking.QueryVectorOperator

/-!
# Recovering relative distance for signs from an extra constant coordinate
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

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] {r : ℕ}
    {A : Matrix I J ℂ} {B : Matrix I L ℂ} {Y : BitString n → BitString w}

/-- Entrywise conversion of Boolean matrices to signs. -/
def signedMatrix (A : Matrix I J ℂ) : Matrix I J ℂ := Matrix.of fun x i => 1-2*A x i

def anchored (B : Matrix I L ℂ) := B.fromCols (Matrix.of (fun _ _ => 1) : Matrix I Unit ℂ)

omit [Fintype I] [Fintype J] [Fintype L] in
theorem signed_join (A : Matrix I J ℂ) (B : Matrix I L ℂ) :
    signedMatrix (A.fromCols B) = (signedMatrix A).fromCols (signedMatrix B) := by
  ext x i
  cases i <;> rfl

omit [Fintype I] in
theorem signed_apply (A : Matrix I J ℂ) (u : J → ℂ) (x : I) :
    (signedMatrix A).mulVec u x = (∑ i, u i) - 2*A.mulVec u x := by
  simp only [Matrix.mulVec,dotProduct,signedMatrix,Matrix.of_apply,sub_mul,one_mul,
    sum_sub_distrib,mul_assoc,mul_sum]

theorem DistanceMod.signed (h : DistanceMod r A (anchored B)) :
    DistanceMod r (signedMatrix A) (signedMatrix B) := by
  intro u hu v
  let c := ((∑ i, u i) - (∑ i, v i))/2
  apply (h.block u hu v (fun _ => c)).trans_le
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hx).2 ?_⟩
  rw [signed_apply,signed_apply] at e
  rw [show (Matrix.of (fun _ _ => 1) : Matrix I Unit ℂ).mulVec (fun _ => c) x = c by simp [Matrix.mulVec,dotProduct]]
  unfold c
  linear_combination -e / 2

def addTrue (Y : BitString n → BitString w) : BitString n → BitString (w+1) :=
  fun x => Fin.cons true (Y x)

theorem addTrue_cost (q : Mode) (Y : BitString n → BitString w) :
    Mode.prices.cost (coordinates (addTrue Y)) ≤ q.cost (coordinates Y) + 1 := by
  have hs : coordinates (addTrue Y) ⊆ coordinates Y ∪ {fun _ => true} := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inr (by simp [addTrue])
    | succ i => exact Or.inl ⟨i,by simp [addTrue]⟩
  apply Nat.ceil_le.mpr
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained (coordinates (addTrue Y))
  rw [← hp,Nat.cast_add]
  apply le_trans _ (add_le_add ((price_le_maximum p hb (coordinates Y)).trans
    (q.price_le _)) ((price_le_maximum p hb {fun _ => true}).trans ((maximum_complexity _).trans
      (Nat.cast_le.mpr (Synthesis.const (s:=inputs n) true).complexity_le))))
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (p.mono hs).trans (price_union p _ _)) (by positivity)

theorem addTrue_span (Y : BitString n → BitString w) :
    LinearMap.range (anchored (table ℂ Y)).mulVecLin ≤
      LinearMap.range (table ℂ (addTrue Y)).mulVecLin := by
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact ⟨i.succ,by funext x;simp [table,anchored,addTrue,Cube.row]⟩
  | inr i => exact ⟨0,by funext x;simp [table,anchored,addTrue,Cube.row]⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
