module

public import QGCT.Quantum.NonlinearBasis

/-!
# Packing a fiber using translations that flip independent signals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical


variable {S F R' : Finset ((I → Bool) → Bool)}

variable {B : Finset (I → Bool)}

def Stable (B : Finset (I → Bool)) (P : (I → Bool) → Bool) :=
  ∀ x ∈ B, ∀ y ∈ B, P x = P y

lemma Stable.union [Fintype I] (h : Stable B P) (he : ∀ x, P (shift x z) = P x) :
    Stable (B ∪ B.image (fun x => shift x z)) P := by
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact h _ hx _ hy
  · obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    exact (h _ hx _ hy').trans (he y').symm
  · obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
    exact (he x').trans (h _ hx' _ hy)
  obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
  exact (he x').trans ((h _ hx' _ hy').trans (he y').symm)

lemma Stable.double [Fintype I] (h : Stable B Q) (he : ∀ x, Q (shift x z) ≠ Q x) :
    (B ∪ B.image (fun x => shift x z)).card = 2*B.card := by
  have hd : Disjoint B (B.image (fun x => shift x z)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact he y (h _ hx _ hy')
  have hi : Function.Involutive (fun x => shift x z) := fun _ => cancel' _ _
  rw [card_union_of_disjoint hd,card_image_of_injective _ hi.injective,two_mul]

lemma Independent.packing [Fintype I] (h : Independent S) (hb : ∀ Q ∈ S, Stable B Q) :
    2^S.card*B.card ≤ volume I := by
  induction S using Finset.induction_on generalizing B with
  | empty => simpa [volume] using card_le_univ B
  | @insert Q S hq ih =>
    obtain ⟨z,hz,hp⟩ := h Q (mem_insert_self _ _)
    let D := B ∪ B.image (fun x => shift x z)
    have hD : D.card = 2*B.card := (hb Q (mem_insert_self _ _)).double hz
    have hd (P) (e : P ∈ S) : Stable D P := by
      have ep : P ≠ Q := fun eq => hq (eq ▸ e)
      exact (hb _ (mem_insert_of_mem e)).union (hp _ (mem_insert_of_mem e) ep)
    have hu := ih (h.subset (subset_insert _ _)) hd
    rw [hD] at hu
    rwa [card_insert_of_notMem hq,pow_succ,mul_assoc]


end QGCT.Quantum.Nonlinear
