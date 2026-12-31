module

public import QGCT.Masking.QueryVectorGLJump

/-!
# Balancing independent blocks by a one-point recoloring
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

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

namespace BalancedBlocks

variable {M : Type*} [Fintype M] [DecidableEq M] {g : I → M} {a b : M} {x : I}

def Proper (F : I → J) (g : I → M) :=
  ∀ x y, F x=F y → g x=g y → x=y

omit [DecidableEq I] [Fintype M] in
theorem Proper.move (h : Proper F g)
    (hh : #(labelClass g b)<#(labelClass g a)) :
    ∃ x, g x=a ∧ ∀ y, g y=b → F y≠F x := by
  by_contra! he
  have hx (x : labelClass g a) : ∃ y : labelClass g b, F y=F x := by
    obtain ⟨y,hy,he⟩ := he x (mem_filter.mp x.property).2
    exact ⟨⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩,he⟩
  choose d hd using hx
  have hi : Function.Injective d := by
    intro i j hij
    apply Subtype.ext
    apply h
    · rw [← hd i,hij,hd]
    exact (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
  have ht := Fintype.card_le_of_injective d hi
  rw [Fintype.card_coe,Fintype.card_coe] at ht
  exact hh.not_ge ht

omit [Fintype I] [Fintype M] [DecidableEq M] in
theorem Proper.update (h : Proper F g) (hx : ∀ y, g y=b → F y≠F x) :
    Proper F (Function.update g x b) := by
  intro y z he hh
  by_cases hy : y=x
  · subst y
    by_cases hz : z=x
    · exact hz.symm
    simp [Function.update,hz] at hh
    exact False.elim (hx z hh.symm he.symm)
  by_cases hz : z=x
  · subst z
    simp [Function.update,hy] at hh
    exact False.elim (hx y hh he)
  exact h _ _ he (by simpa [Function.update,hy,hz] using hh)

def energy (g : I → M) := ∑ a, #(labelClass g a)^2

theorem energy_update (hx : g x=a)
    (hh : #(labelClass g b)+1<#(labelClass g a)) :
    energy (Function.update g x b) < energy g := by
  let f := Function.update g x b
  have h : a≠b := by intro h;rw [h] at hh;omega
  have ha : labelClass f a = (labelClass g a).erase x := by
    ext y
    by_cases he : y=x
    · simp [he,labelClass,f,Ne.symm h]
    simp [labelClass,f,he]
  have hb : labelClass f b = insert x (labelClass g b) := by
    ext y
    by_cases he : y=x
    · simp [he,labelClass,f]
    simp [labelClass,f,he]
  have he (t) (ha : t≠a) (hb : t≠b) : labelClass f t = labelClass g t := by
    ext y
    by_cases hy : y=x
    · simp [hy,labelClass,f,Ne.symm hb,hx,Ne.symm ha]
    simp [labelClass,f,hy]
  let T := (univ.erase a).erase b
  have ht : ∑ t ∈ T, #(labelClass f t)^2 = ∑ t ∈ T, #(labelClass g t)^2 := by
    apply sum_congr rfl
    intro t h
    rw [he t (mem_erase.mp (mem_erase.mp h).2).1 (mem_erase.mp h).1]
  have hv (g : I → M) : energy g = ∑ t ∈ T, #(labelClass g t)^2 +
      #(labelClass g b)^2 + #(labelClass g a)^2 := by
    unfold T energy
    rw [sum_erase_add _ _ (by simp [Ne.symm h] : b∈univ.erase a),sum_erase_add _ _ (mem_univ a)]
  change energy f < _
  rw [hv f,hv g,ht,ha,hb,card_erase_of_mem (by simp [labelClass,hx]),
    card_insert_of_notMem (by simp [labelClass,hx,h])]
  have hv : #(labelClass g a)=#(labelClass g a)-1+1 := by omega
  nth_rw 2 [hv]
  nlinarith [show #(labelClass g b)<#(labelClass g a)-1 by omega]


end BalancedBlocks

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
