module

public import QGCT.Consistency.FirstError

/-!
# Three choices per ternary clause preserving one evaluation

Fix any assignment. In each ternary clause choose two distinct
binary shortenings preserving that clause's value. Also permit
leaving it untouched. Choices are independent and distinct on
the original encoded inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Faces

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization QGCT.Consistency.Benchmark

variable {A B C : Clause ℕ} {φ ψ ρ s t : Formula} {u v w : Term} {τ : ℕ → Bool}


def Short (τ : ℕ → Bool) (C B : Clause ℕ) :=
  B.Sublist C ∧ B.length = 2 ∧ Clause.eval τ B = Clause.eval τ C

theorem alternatives (h : Block n [u,v,w]) (τ : ℕ → Bool) :
    ∃ A B, A ≠ B ∧ Short τ [u,v,w] A ∧ Short τ [u,v,w] B := by
  have hn := h.2.2.1
  have hu : u ≠ v := fun he => by simp [he] at hn
  have hw : v ≠ w := fun he => by simp [he] at hn
  have h₁ : List.Sublist [v,w] [u,v,w] := (List.Sublist.refl _).cons _
  have h₂ : List.Sublist [u,w] [u,v,w] := ((List.Sublist.refl _).cons _).cons_cons _
  have h₃ : List.Sublist [u,v] [u,v,w] :=
    (((List.Sublist.refl _).cons _).cons_cons _).cons_cons _
  cases he : Literal.eval τ u with
  | true =>
    exact ⟨[u,v],[u,w],by simp [hw],⟨h₃,rfl,by simp [Clause.eval,he]⟩,
      ⟨h₂,rfl,by simp [Clause.eval,he]⟩⟩
  | false =>
    cases hv : Literal.eval τ v with
    | true =>
      exact ⟨[v,w],[u,v],by simp [hu.symm],⟨h₁,rfl,by simp [Clause.eval,he,hv]⟩,
        ⟨h₃,rfl,by simp [Clause.eval,he,hv]⟩⟩
    | false =>
      exact ⟨[v,w],[u,w],by simp [hu.symm],⟨h₁,rfl,by simp [Clause.eval,he,hv]⟩,
        ⟨h₂,rfl,by simp [Clause.eval,he,hv]⟩⟩

theorem choices (h : Block n C) (τ : ℕ → Bool) :
    ∃ U : Finset (Clause ℕ), U.card = 3^(C.length-2) ∧ C ∈ U ∧
      ∀ B ∈ U, B.Sublist C ∧ 2 ≤ B.length ∧ Clause.eval τ B = Clause.eval τ C := by
  by_cases hh : C.length = 2
  · exact ⟨{C},by simp [hh],mem_singleton_self _,fun B hb => by
      rw [mem_singleton.mp hb]; exact ⟨List.Sublist.refl _,hh.ge,rfl⟩⟩
  have ht : C.length = 3 := by have := h.1; have := h.2.1; omega
  obtain ⟨A,B,hab,ha,hb⟩ : ∃ A B, A ≠ B ∧ Short τ C A ∧ Short τ C B := by
    obtain ⟨u,v,w,rfl⟩ := Width.three ht
    exact alternatives h τ
  have hca : C ≠ A := fun he => by have := ha.2.1; rw [he] at ht; omega
  have hcb : C ≠ B := fun he => by have := hb.2.1; rw [he] at ht; omega
  refine ⟨{C,A,B},by simp [hca,hcb,hab,ht],by simp,?_⟩
  intro D hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · exact ⟨List.Sublist.refl _,h.1,rfl⟩
  · exact ⟨ha.1,ha.2.1.ge,ha.2.2⟩
  exact ⟨hb.1,hb.2.1.ge,hb.2.2⟩

theorem box (h : Mixed n φ) (τ : ℕ → Bool) :
    ∃ S : Finset Formula, S.card = 3^degree φ ∧ φ ∈ S ∧
      ∀ ψ ∈ S, Trim ψ φ ∧ CNF.eval τ ψ = CNF.eval τ φ := by
  induction φ with
  | nil =>
    exact ⟨{[]},by simp [degree],by simp,fun _ he => by rw [mem_singleton.mp he]; exact ⟨.nil,rfl⟩⟩
  | cons C φ ih =>
    obtain ⟨S,hs,hφ,hh⟩ := ih h.tail
    obtain ⟨U,hu,hc,hv⟩ := choices h.head τ
    let cons (z : Clause ℕ × Formula) := z.1 :: z.2
    have hi : Function.Injective cons := fun _ _ he =>
      Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
    refine ⟨(U ×ˢ S).image cons,?_,mem_image.mpr ⟨(C,φ),mem_product.mpr ⟨hc,hφ⟩,rfl⟩,?_⟩
    · rw [card_image_of_injective _ hi,card_product,hu,hs,degree,pow_add]
    intro ρ hρ
    obtain ⟨⟨B,ψ⟩,hz,rfl⟩ := mem_image.mp hρ
    obtain ⟨hb,hψ⟩ := mem_product.mp hz
    obtain ⟨h₁,h₂,h₃⟩ := hv B hb
    obtain ⟨h₄,h₅⟩ := hh ψ hψ
    exact ⟨.cons ⟨h₁,h₂⟩ h₄,by simp only [cons,CNF.eval_cons,h₃,h₅]⟩

theorem Trim.reflect (h : Trim ψ φ) (he : CNF.eval τ ψ = true) : CNF.eval τ φ = true := by
  unfold Trim at h
  induction h with
  | nil => exact he
  | cons hb _ ih =>
    rw [CNF.eval_cons,Bool.and_eq_true] at he ⊢
    obtain ⟨a,ha,hτ⟩ := List.any_eq_true.mp he.1
    exact ⟨List.any_eq_true.mpr ⟨a,hb.1.subset ha,hτ⟩,ih he.2⟩

end QGCT.Consistency.Faces
