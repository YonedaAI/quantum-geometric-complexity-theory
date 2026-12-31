module

public import QGCT.Masking.ProbeNormalize

/-!
# Bounded multiplicities at arbitrarily high moment orders

At half-order t ≥ n+1, a fixed family of queries with multiplicities
at most four per position recovers the normalized row distribution.
In particular it recovers all even tensor entries on the list, with
no restriction on the order of the entries to be recovered.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Positions.Stencil

variable {n d t : ℕ}

theorem high_select (z : Fin d → BitString n) (ht : n+1 ≤ t) :
    ∃ Q : Scalar.Collection n,
      Q.card ≤ Scalar.draws n * 5^(n+2) ∧
      (∀ q ∈ Q, ∃ w, q = query z w) ∧
      ∀ f g, Scalar.Same Q t f g → ∀ k, ∀ p : Fin (2*k) → Fin d,
        moment f (z ∘ p) = moment g (z ∘ p) := by
  let D (fg : BooleanFunction n × BooleanFunction n) := univ.filter fun w : Fin d → Fin 5 =>
    Scalar.value (query z w) t fg.1 ≠ Scalar.value (query z w) t fg.2
  have hI : Fintype.card (BooleanFunction n × BooleanFunction n) < 2^(Scalar.draws n) := by
    simp only [Scalar.draws,BooleanFunction,BitString,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨p,hp⟩ := hits_dense D (by positivity : 0 < 5^(n+2)) hI
  let pick (i : Fin (Scalar.draws n) × Fin (5^(n+2))) := query z (p i.1 i.2)
  refine ⟨univ.image pick,card_image_le.trans (by simp),?_,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact ⟨_,rfl⟩
  intro f g hh k u
  by_cases hk : k = 0
  · subst k
    simp [moment]
  let j := u ⟨0,by omega⟩
  apply recovered (j := j)
  intro h
  obtain ⟨i,k,hik⟩ := hp (f,g) (value_density z j ht h)
  exact (mem_filter.mp hik).2 (hh (pick (i,k)) (mem_image_of_mem _ (mem_univ _)))

end Positions.Stencil
namespace Positions.Scalar

variable {n t : ℕ}

def boundedCount (n : ℕ) := draws n * 5^(n+2)

theorem select_pool (U : Pool n) (t : ℕ) :
    ∃ Q : Collection n, Q.card ≤ boundedCount n ∧
      (∀ q ∈ Q, q.1 ≤ 4*U.card ∧ support q ⊆ U) ∧
      ∀ f g, Same Q t f g → ∀ xs : Fin (2*t) → BitString n,
        (∀ i, xs i ∈ U) → moment f xs = moment g xs := by
  rcases lt_or_ge t (n+1) with ht|ht
  · obtain ⟨F,hf,hs,he⟩ := select_subsets U t
    refine ⟨F.image distinct,card_image_le.trans (hf.trans ?_),?_,?_⟩
    · apply Nat.mul_le_mul_left
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (by decide : 2^2 ≤ 5) t).trans
        (Nat.pow_le_pow_right (by decide) (show t ≤ n+2 by omega))
    · intro q hq
      obtain ⟨V,hv,rfl⟩ := mem_image.mp hq
      have hh := card_le_card (hs V hv)
      refine ⟨show V.card ≤ _ by omega,?_⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hs V hv (V.equivFin.symm i).property
    exact fun f g hm => he f g (fun V hv => hm _ (mem_image_of_mem _ hv))
  obtain ⟨Q,hq,hs,he⟩ := Stencil.high_select (enumerate U) ht
  refine ⟨Q,hq,?_,?_⟩
  · intro q hq'
    obtain ⟨w,rfl⟩ := hs q hq'
    refine ⟨Stencil.query_length _ _,(expand_support _ _).trans ?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (U.equivFin.symm i).property
  intro f g hm xs hx
  have hh := he f g hm t (fun i => U.equivFin ⟨xs i,hx i⟩)
  have hx' : enumerate U ∘ (fun i => U.equivFin ⟨xs i,hx i⟩) = xs := by
    funext i
    simp [enumerate]
  rwa [hx'] at hh

end Positions.Scalar

end QGCT.Masking
