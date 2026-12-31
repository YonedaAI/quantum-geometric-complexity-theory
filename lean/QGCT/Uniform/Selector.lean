module

public import QGCT.Uniform.Scan
import CslibFrontier.Computability.Complexity.Classes.EXP.PaddedP
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Tactic.PolyTime

/-!
# The isolation selector preserves EXP
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open scoped Classical

namespace QGCT.Uniform.Level

namespace Isolation

variable {q : Word × ℕ → Bool} {B : Set Word} {t i k n : ℕ} {x : Word}

@[fun_prop]
theorem test_poly {α : Type} {enc : α ↪ List Bool}
    {i t k n : α → ℕ} (hq : ComputableInPolyTime q (encProd encBits encUnary) encBool)
    (ht : ComputableInPolyTime t enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun y => goodAt q (t y) (n y) (k y) (i y)) enc encBool :=
  (good_poly hq).comp (ht.prod (hn.prod (hk.prod hi)))

def chosenAt (q : Word × ℕ → Bool) (t n i : ℕ) :=
  (List.range (n+1)).any fun k =>
    goodAt q t n k i &&
    ((List.range t).all fun j => !(goodAt q t n k j) || decide (i ≤ j)) &&
    (decide (k = n) || (List.range t).all fun j => !(goodAt q t n (k+1) j))

theorem chosen_iff (h : Fits n t)
    (hq : ∀ x : Word, x.length = n → (q (x,t) = true ↔ x ∈ B)) (i : ℕ) :
    chosenAt q t n i = true ↔ Chosen B n i := by
  simp only [chosenAt,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,decide_eq_true_eq,Chosen]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  rw [good_iff h hk hq, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr
  · refine ⟨fun hp j hj => ?_,fun hp j _ => ?_⟩
    · exact (hp j (h.word hj.1)).resolve_left (not_not.mpr ((good_iff h hk hq j).mpr hj))
    exact or_iff_not_imp_left.mpr (fun hj => hp j ((good_iff h hk hq j).mp (not_not.mp hj)))
  by_cases he : k = n
  · exact iff_of_true (Or.inl he) (Or.inl he)
  have ht : k+1 ≤ n := by omega
  rw [or_iff_right he,or_iff_right he]
  exact ⟨fun hp j hj => hp j (h.word hj.1) ((good_iff h ht hq j).mpr hj),
    fun hp j _ hj => hp j ((good_iff h ht hq j).mp hj)⟩

def locate (q : Word × ℕ → Bool) (p : Word × ℕ) :=
  (List.range p.2).any fun i => decide (word i = p.1) && chosenAt q p.2 p.1.length i

theorem locate_iff (h : Fits x.length t)
    (hq : ∀ y : Word, y.length = x.length → (q (y,t) = true ↔ y ∈ B)) :
    locate q (x,t) = true ↔ x ∈ selector B := by
  simp only [locate,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    chosen_iff h hq,selector,Set.mem_ofPred_eq]
  refine ⟨?_,fun hx => ⟨index x,h.small rfl,word_index _,hx⟩⟩
  rintro ⟨i,_,rfl,hi⟩
  rwa [index_word]

set_option maxHeartbeats 1200000 in
theorem locate_poly (hq : ComputableInPolyTime q (encProd encBits encUnary) encBool) :
    ComputableInPolyTime (locate q) (encProd encBits encUnary) encBool := by
  polytime [locate,chosenAt]

theorem preserves_exp (hb : B ∈ EXP encBits) : selector B ∈ EXP encBits := by
  obtain ⟨L,hL,f,hf,he⟩ := exists_mem_P_delimit_append_mem_iff_of_mem_EXP hb
  obtain ⟨p,hp,hm⟩ := mem_P.mp hL
  let q := p ∘ encProd encBits encUnary
  have hq : ComputableInPolyTime q (encProd encBits encUnary) encBool :=
    hp.comp (.of_eq fun _ => rfl)
  let g (x : Word) := (x.length+1)*(x.length+1) + f x.length
  have hg : ComputableInPolyTime g encBits encUnary := by unfold g; fun_prop
  have hx := setOf_mem_EXP_of_computableInPolyTime_pad (locate_poly hq) hg
  convert hx using 1
  ext x
  symm
  have h : Fits x.length (2^g x) :=
    (fits _).mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  apply locate_iff h
  intro y hy
  change p (delimit (encBits y) ++ encUnary (2^g x)) = true ↔ _
  rw [← hm,he]
  have hl : (encUnary (2^g x)).length = 2^g x := by simp
  rw [hl,Turing.MultiTapeTM.encBits_apply,hy]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

end Isolation
end QGCT.Uniform.Level
