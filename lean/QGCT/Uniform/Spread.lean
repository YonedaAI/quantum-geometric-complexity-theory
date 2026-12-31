module

public import QGCT.Uniform.Capacity
import CslibFrontier.Computability.Complexity.Classes.EXP.PaddedP
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime

import Mathlib.Data.Set.Finite.List

/-!
# Same-length projection of EXP and large opposite cylinders
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open scoped Classical

namespace QGCT.Uniform.Level

def spread (B : Set Word) (R : Word × Word → Bool) :=
  {x : Word | ∃ y ∈ B, y.length = x.length ∧ R (x,y) = true}

variable {B : Set Word}

theorem spread_exp (hb : B ∈ EXP encBits) {R : Word × Word → Bool}
    (hR : ComputableInPolyTime R (encProd encBits encBits) encBool) :
    spread B R ∈ EXP encBits := by
  obtain ⟨L,hL,f,hf,he⟩ := exists_mem_P_delimit_append_mem_iff_of_mem_EXP hb
  obtain ⟨p,hp,hm⟩ := mem_P.mp hL
  let q := p ∘ encProd encBits encUnary
  have hq : ComputableInPolyTime q (encProd encBits encUnary) encBool :=
    hp.comp (.of_eq fun _ => rfl)
  let g (x : Word) := x.length + 1 + f x.length
  have hg : ComputableInPolyTime g encBits encUnary := by unfold g; fun_prop
  let F (u : Word × ℕ) := (List.range u.2).any fun i =>
    decide ((word i).length = u.1.length) && q (word i,u.2) && R (u.1,word i)
  have hF : ComputableInPolyTime F (encProd encBits encUnary) encBool := by
    unfold F
    fun_prop
  convert setOf_mem_EXP_of_computableInPolyTime_pad hF hg using 1
  ext x
  have ht (y : Word) (hy : y.length = x.length) : q (y,2^g x) = true ↔ y ∈ B := by
    change p (delimit (encBits y) ++ encUnary (2^g x)) = true ↔ _
    rw [← hm,he]
    have hl : (encUnary (2^g x)).length = 2^g x := by simp
    rw [hl,Turing.MultiTapeTM.encBits_apply,hy]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  simp only [spread,Set.mem_ofPred_eq,F,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,hl,hr⟩
    have hw : index y < 2^g x := by
      have hs := index_add_two_le y
      rw [hl] at hs
      exact lt_of_lt_of_le (show index y < 2^(x.length+1) by omega)
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    refine ⟨index y,hw,?_⟩
    rw [word_index]
    exact ⟨⟨hl,(ht _ hl).mpr hy⟩,hr⟩
  rintro ⟨j,_,⟨hl,hj⟩,hr⟩
  exact ⟨word j,(ht _ hl).mp hj,hl,hr⟩

def firstBit (x : Word) := x.getD 0 false

theorem first_poly : {x | firstBit x = true} ∈ P encBits :=
  mem_P.mpr ⟨_,by polytime [firstBit],fun _ => Iff.rfl⟩

def opposite (B : Set Word) :=
  spread B (fun p => decide (firstBit p.1 ≠ firstBit p.2))

theorem opposite_exp (hb : B ∈ EXP encBits) : opposite B ∈ EXP encBits :=
  spread_exp hb (by polytime [firstBit])

theorem Covered.bound_family (hc : Covered B) :
    ∃ k : ℕ, ∀ f : Fin (k+1) → Word, Function.Injective f →
      (∀ i, f i ∈ B) → (∀ i j, (f i).length = (f j).length) → False := by
  obtain ⟨k,hk⟩ := hc
  refine ⟨k,fun f hf hb hl => ?_⟩
  let g (i : Fin (k+1)) : Fin k :=
    ⟨(hk (f i) (hb i)).choose,(hk (f i) (hb i)).choose_spec.1⟩
  have hg (i : Fin (k+1)) : Isolates (requirement (g i)) (f i) :=
    (hk _ (hb i)).choose_spec.2
  have hin : Function.Injective g := by
    intro i j he
    exact hf ((hg i).2 _ (by rw [he]; exact (hg j).1) (hl j i))
  simpa using Fintype.card_le_of_injective g hin

theorem opposite_large (hb : B.Infinite) : ¬Covered (opposite B) := by
  intro hc
  obtain ⟨k,hk⟩ := hc.bound_family
  obtain ⟨x,hx,hxl⟩ := hb.exists_notMem_finite (List.finite_length_le Bool k)
  have hl : k < x.length := lt_of_not_ge hxl
  let f (i : Fin (k+1)) := (!firstBit x) :: mark i (x.length-1)
  have hi (i : Fin (k+1)) : (i:ℕ) ≤ x.length-1 := by omega
  have he (i) : (f i).length = x.length := by
    rw [show f i = _ :: _ from rfl,List.length_cons,mark_length (hi i)]
    omega
  apply hk f _ _ (fun i j => (he i).trans (he j).symm)
  · intro i j hij
    apply Fin.ext
    have hc := congrArg (List.count true) (List.cons.inj hij).2
    simpa [mark,List.count_replicate] using hc
  intro i
  refine ⟨x,hx,(he i).symm,decide_eq_true ?_⟩
  change (!firstBit x) ≠ firstBit x
  cases firstBit x <;> decide

end QGCT.Uniform.Level
