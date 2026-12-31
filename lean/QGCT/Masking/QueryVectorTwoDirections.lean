module

public import QGCT.Masking.QueryVectorPartialMaps

/-!
# Reading both directions of a near intertwiner without charging the inverse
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

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)

theorem both_directions (f g : BooleanFunction n) (P R : BitString n → BitString n)
    (D : BitString n → Prop) [DecidablePred D] (hd : #{x | D x} ≤ d)
    (h : ∀ x, ¬D x → f x = g (P x) ∧ R (P x) = x) :
    Noise.edits f (g ∘ P) ≤ d ∧ Noise.edits g (f ∘ R) ≤ d := by
  constructor
  · apply le_trans _ hd
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    exact (mem_filter.mp hx).2 (h x hn).1
  have he : #{x | ¬D x} ≤ #{y | ¬(g y ≠ (f ∘ R) y)} := by
    apply card_le_card_of_injOn P
    · intro x hx
      obtain ⟨he,hp⟩ := h x (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,by simp [hp,he]⟩
    intro x hx y hy hxy
    exact (h x (mem_filter.mp hx).2).2.symm.trans
      ((congrArg R hxy).trans (h y (mem_filter.mp hy).2).2)
  have ha := card_filter_add_card_filter_not (s:=univ) (fun x => D x)
  have hb := card_filter_add_card_filter_not (s:=univ) (fun y => g y ≠ (f ∘ R) y)
  unfold Noise.edits
  omega

def rankBudget (f g : BooleanFunction n) (π : Equiv.Perm V) (U : Matrix V V ℂ) :=
  2*(U * (probeFrob h s f).val - (probeFrob h t g).val * U).rank + 4*(U-basisMap ℂ π).rank

theorem Captures.errors {C : RowCode n k} {π : Equiv.Perm V} (hC : Captures C π)
    (f g : BooleanFunction n) (U : Matrix V V ℂ) :
    Noise.edits f (g ∘ RowCode.push C) ≤ rankBudget h s t f g π U ∧
    Noise.edits g (f ∘ RowCode.pull C) ≤ rankBudget h s t f g π U := by
  let A := (probeFrob h s f).val
  let B := (probeFrob h t g).val
  let D := A - B.submatrix π π
  let i : Q := QuotientGroup.mk 1
  apply both_directions _ _ _ _ (fun x => D (fun _ => x) (fun _ => x) ≠ 0)
  · have hr := (basisMap ℂ π * A - B * basisMap ℂ π).rank_submatrix_le_of_finite_width π id
    rw [perm_defect] at hr
    apply le_trans _ (show 2*D.rank ≤ rankBudget h s t f g π U from ?_)
    · apply le_trans _ (sparse_diag D 2 (defect_sparse h s t f g π))
      apply card_le_card_of_injOn (fun x _ => x) _
        (show Function.Injective (fun x : BitString n => fun _ : Q => x)
          from fun _ _ he => congrFun he i).injOn
      exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    apply (Nat.mul_le_mul_left _ (hr.trans (defect_bound _ _ U _))).trans
    unfold rankBudget
    dsimp [A,B]
    exact le_of_eq (by ring)
  intro x hx
  have he : A (fun _ => x) (fun _ => x) = B (π (fun _ => x)) (π (fun _ => x)) :=
    sub_eq_zero.mp (not_not.mp hx)
  have hu : B (π (fun _ => x)) (π (fun _ => x)) ≠ 0 := by
    rw [← he]
    exact (induced_diagonal_ne_zero_iff h s f _).mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (induced_diagonal_ne_zero_iff h t g _).mp hu
  have hq := diagonal_match h s t f g π i x he
  rw [constantPart,hy] at hq
  obtain ⟨hp,hp'⟩ := hC.evaluate i hy
  rw [hp]
  exact ⟨hq,hp'⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
