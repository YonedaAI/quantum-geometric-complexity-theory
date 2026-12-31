module

public import QGCT.Masking.QueryVectorVariation

/-!
# One-site restrictions of tensor tuples and projection descriptions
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
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

def line (i : I) (z : R) (x : BitString n) : R := Function.update z i x

@[simp] theorem line_at (i : I) (z : R) (x : BitString n) : line i z x i = x :=
  by simp [line]

theorem line_off {i j : I} (z : R) (x : BitString n) (h : j≠i) : line i z x j = z j :=
  by simp [line,h]

theorem line_varies (a : I × Fin n ≃ Fin N) (i : I) (z : R) :
    #(vary (pack a ∘ line i z)) ≤ n := by
  let S := univ.image fun l => a (i,l)
  apply le_trans _ (show #S ≤ n by simpa using card_image_le (f:=fun l => a (i,l)) (s:=univ))
  apply card_le_card
  intro j hj
  obtain ⟨x,hx⟩ := (mem_filter.mp hj).2
  have he : (a.symm j).1 = i := by
    by_contra hn
    apply hx
    change line i z x (a.symm j).1 (a.symm j).2 =
      line i z (origin n) (a.symm j).1 (a.symm j).2
    rw [line_off _ _ hn,line_off _ _ hn]
  exact mem_image.mpr ⟨(a.symm j).2,mem_univ _,by rw [← he]; simp⟩

theorem vary_project (u : BitString n → BitString N) (hu : #(vary u) ≤ d) :
    ∃ b : Fin N → Fin (d+2), ∀ x, ∃ z : BitString (d+2), (z ∘ b) = u x := by
  let S := vary u
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (S ⊕ Bool) ≤ Fintype.card (Fin (d+2)) by
      simp [S];exact hu)
  let v : Fin N → (S ⊕ Bool) := fun i => if hi : i∈S then Sum.inl ⟨i,hi⟩ else Sum.inr (u (origin n) i)
  refine ⟨e ∘ v,fun x => ?_⟩
  let g := Sum.elim (fun i : S => u x i.val) id
  refine ⟨Function.extend e g (origin _),?_⟩
  funext i
  rw [Function.comp_apply,Function.comp_apply,e.injective.extend_apply]
  by_cases hi : i∈S
  · rw [show v i = Sum.inl ⟨i,hi⟩ by simp [v,hi]]
    rfl
  rw [show v i = Sum.inr (u (origin n) i) by simp [v,hi]]
  exact (of_not_not fun he => hi (mem_filter.mpr ⟨mem_univ _,x,he⟩)).symm

variable [Fintype I]

def varyingSites (u : BitString n → R) :=
  univ.filter fun i => ∃ x, u x i ≠ u (origin n) i

theorem vary_sites (a : I × Fin n ≃ Fin N) (u : BitString n → R) :
    #(varyingSites u) ≤ #(vary (pack a ∘ u)) := by
  apply le_trans _ (card_image_le (s:=vary (pack a ∘ u)) (f:=fun l => (a.symm l).1))
  apply card_le_card
  intro i hi
  obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  refine mem_image.mpr ⟨a (i,j),mem_filter.mpr ⟨mem_univ _,x,?_⟩,by simp⟩
  simpa [pack] using hj

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
