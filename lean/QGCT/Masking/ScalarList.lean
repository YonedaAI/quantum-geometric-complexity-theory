module

public import QGCT.Masking.ScalarGrid

/-!
# Ordinary unsigned response lists

Integer multiplicities can be implemented by repeating input positions.
The public label function is identically false, so every summand enters
the correlation with coefficient +1. The list length includes repetitions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments

namespace Positions.Scalar

abbrev Query (n : ℕ) := Σ m : ℕ, Fin m → BitString n
abbrev Collection (n : ℕ) := Finset (Query n)

variable {n d m t : ℕ}

def support (q : Query n) : Pool n := univ.image q.2

def value (q : Query n) (t : ℕ) (f : BooleanFunction n) :=
  response t (fun _ => false) q.2 f

def Same (Q : Collection n) (t : ℕ) (f g : BooleanFunction n) :=
  ∀ q ∈ Q, value q t f = value q t g

theorem support_length (q : Query n) : (support q).card ≤ q.1 :=
  card_image_le.trans (by simp)

def expand (z : Fin d → BitString n) (w : Fin d → ℕ) : Query n :=
  let I := Σ i, Fin (w i)
  ⟨Fintype.card I,fun j => z (((Fintype.equivFin I).symm j).1)⟩

theorem expand_length (z : Fin d → BitString n) (w : Fin d → ℕ) :
    (expand z w).1 = ∑ i, w i := by simp [expand,Fintype.card_sigma]

theorem expand_support (z : Fin d → BitString n) (w : Fin d → ℕ) :
    support (expand z w) ⊆ univ.image z := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem expand_value (z : Fin d → BitString n) (w : Fin d → ℕ) (t : ℕ)
    (f : BooleanFunction n) :
    value (expand z w) t f =
      MvPolynomial.eval (fun i => (w i:ℝ)) (polynomial z f (fun _ => 1) (2*t)) := by
  simp only [value,response,polynomial,form,map_sum,map_mul,map_pow,MvPolynomial.eval_C,
    MvPolynomial.eval_X,one_mul]
  apply sum_congr rfl
  intro a _
  congr 1
  let I := Σ i, Fin (w i)
  let p (i : I) := sign (f (shift a (z i.1)))
  have hh : correlation (fun _ => false) (expand z w).2 f a = ∑ i : I, p i := by
    apply Fintype.sum_equiv (Fintype.equivFin I).symm
    intro i
    exact one_mul _
  rw [hh,Fintype.sum_sigma]
  simp [p,mul_comm]

theorem grid_query (z : Fin d → BitString n) (v : grid d (2*t)) :
    ∃ q : Query n, q.1 ≤ 4*t*d ∧ support q ⊆ univ.image z ∧
      ∀ f : BooleanFunction n, value q t f =
        MvPolynomial.eval v.val (polynomial z f (fun _ => 1) (2*t)) := by
  choose w hw he using grid_nat v
  refine ⟨expand z w,?_,expand_support _ _,fun f => ?_⟩
  · rw [expand_length]
    exact (sum_le_sum fun i _ => hw i).trans (by simp; nlinarith)
  rw [expand_value,show (fun i => (w i:ℝ)) = v.val from funext he]

def enumerate (U : Pool n) (i : Fin U.card) : BitString n := (U.equivFin.symm i).val

theorem scalarize_pool (U : Pool n) (t : ℕ) :
    ∃ Q : Collection n, Q.card ≤ draws n ∧
      (∀ q ∈ Q, q.1 ≤ 4*t*U.card ∧ support q ⊆ U) ∧
      ∀ f g, Same Q t f g → ∀ xs : Fin (2*t) → BitString n,
        (∀ i, xs i ∈ U) → moment f xs = moment g xs := by
  obtain ⟨v,hv⟩ := separates (enumerate U) (2*t)
  choose q hq hs he using fun j => grid_query (enumerate U) (v j)
  refine ⟨univ.image q,card_image_le.trans (by simp),?_,?_⟩
  · intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    refine ⟨hq j,(hs j).trans ?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (U.equivFin.symm i).property
  intro f g hm xs hx
  have hh (j) := hm (q j) (mem_image_of_mem _ (mem_univ j))
  simp only [he] at hh
  have ht := hv f g hh (fun i => U.equivFin ⟨xs i,hx i⟩)
  have hx' : enumerate U ∘ (fun i => U.equivFin ⟨xs i,hx i⟩) = xs := by
    funext i
    simp [enumerate]
  rwa [hx'] at ht

end Positions.Scalar

end QGCT.Masking
