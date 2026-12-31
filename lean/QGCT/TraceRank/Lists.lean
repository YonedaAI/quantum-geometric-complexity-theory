module

public import QGCT.TraceRank.Product

/-!
# Communication lower bound for two short lists of witnesses
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.TraceRank

variable {X Y : Type*} {f g : X → Y → ℂ} {k l : ℕ}
open Langlands.Arithmetic Alignment Pairing

open scoped symmDiff
variable {I : Type*} [LinearOrder I] [Fintype I] (o : I)
    (T : Finset (Finset I)) (c : Finset I → ℂ) (b : ℂ)

def affine (A : Finset I) : ℂ :=
  b + ∑ S ∈ T, c S * tracePair o (subsetBits A) S

theorem linear_width (u : X → Finset I) (v : Y → Finset I) :
    Width (fun x y => affine o T c b (u x ∆ v y))
      (1 + T.card * ((rows o).card * 4)) := by
  let f := fun x => subsetBits (u x)
  let g := fun y => subsetBits (v y)
  have e (x : X) (y : Y) :
      subsetBits (u x ∆ v y) = difference f g x y := by
    ext i
    by_cases h : i ∈ u x <;> by_cases h' : i ∈ v y <;>
      simp [subsetBits,difference,mem_symmDiff,f,g,h,h']
  simp only [affine,e]
  exact (const b).add (add_many T
    (fun S x y => c S * tracePair o (difference f g x y) S)
    (fun S _ => (trace_width f g o S).scale (c S)))

/-- The offset need not be zero. Repetitions can be collected into c,
and S is allowed to contain the reserved coordinate. -/
theorem diagonal (P : Finset (Finset I))
    (h : ∀ U ∈ P, ∀ V ∈ P, affine o T c b (U ∆ V) = if U = V then 0 else 1) :
    P.card ≤ 1 + T.card * ((rows o).card * 4) := by
  have he := linear_width o T (fun S => -c S) (1-b)
    (fun x : ↥P => x.val) (fun x : ↥P => x.val)
  rw [← Fintype.card_coe]
  apply identity
  refine he.replace ?_
  intro x y
  have hh := h x.val x.property y.val y.property
  unfold affine at hh ⊢
  simp only [neg_mul,sum_neg_distrib,Subtype.val_inj] at hh ⊢
  split_ifs at * <;> linear_combination -hh

def ExactSparse (r : ℕ) : Prop :=
  ∀ A ⊆ rows o, A.card ≤ r → affine o T c b A = if A = ∅ then 0 else 1

theorem sparse (r : ℕ) (h : ExactSparse o T c b (2*r)) :
    (rows o).card.choose r ≤ 1 + T.card * ((rows o).card * 4) := by
  rw [← card_powersetCard]
  apply diagonal o T c b
  intro U hu V hv
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
  obtain ⟨ht,hf⟩ := mem_powersetCard.mp hv
  have hd : U ∆ V ⊆ U ∪ V := by
    intro i hi
    exact mem_union.mpr ((mem_symmDiff.mp hi).imp And.left And.left)
  have hk : (U ∆ V).card ≤ 2*r := by
    refine ((card_le_card hd).trans (card_union_le _ _)).trans ?_
    omega
  simp only [h _ (hd.trans (union_subset hs ht)) hk,symmDiff_eq_empty]
end QGCT.TraceRank
