module

public import QGCT.Masking.QueryVectorFixedRows

/-!
# Additive errors in the two truth tables and the arithmetic transfer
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

theorem both_noisy (f g f' g' : BooleanFunction n) (P R : BitString n → BitString n)
    (D : BitString n → Prop) [DecidablePred D] (hd : #{x | D x} ≤ d)
    (h : ∀ x, ¬D x → f' x = g' (P x) ∧ R (P x) = x) :
    Noise.edits f (g ∘ P) ≤ d + Noise.edits f f' + Noise.edits g g' ∧
    Noise.edits g (f ∘ R) ≤ d + Noise.edits f f' + Noise.edits g g' := by
  let E := fun x => ¬D x ∧ g (P x) ≠ g' (P x)
  have he : #{x | E x} ≤ Noise.edits g g' := by
    apply card_le_card_of_injOn P
    · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
    intro x hx y hy hxy
    exact (h x (mem_filter.mp hx).2.1).2.symm.trans
      ((congrArg R hxy).trans (h y (mem_filter.mp hy).2.1).2)
  let L : Finset (BitString n) := univ.filter D ∪ univ.filter (fun x => f x ≠ f' x) ∪ univ.filter E
  have hl : #L ≤ d + Noise.edits f f' + Noise.edits g g' :=
    (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_right hd _)) he)
  apply both_directions f g P R (fun x => x ∈ L)
  · simpa using hl
  intro x hx
  have ha : ¬D x := fun hx' =>
    hx (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx'⟩)))
  have hb : f x = f' x := of_not_not fun hx' =>
    hx (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx'⟩)))
  have hc : g (P x) = g' (P x) := of_not_not fun hx' =>
    hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ha,hx'⟩))
  exact ⟨hb.trans ((h x ha).1.trans hc.symm),(h x ha).2⟩

/-- The arbitrary matrix U incurs one rank per unit of intertwining defect
and two per unit of displacement from the proposed row transformation. -/
def transferLoss (f g : BooleanFunction n) (π : Equiv.Perm V) (U : Matrix V V ℂ) :=
  (U * (probeFrob h s f).val - (probeFrob h t g).val * U).rank + 2*(U-basisMap ℂ π).rank

theorem transferLoss_rank (f g : BooleanFunction n) (π : Equiv.Perm V) (U : Matrix V V ℂ) :
    2*transferLoss h s t f g π U = rankBudget h s t f g π U := by unfold rankBudget transferLoss;ring

theorem Captures.joint {C : RowCode n k} {π : Equiv.Perm V} (hC : Captures C π)
    (f g f' g' : BooleanFunction n) (U : Matrix V V ℂ) :
    Noise.edits f (g ∘ RowCode.push C) ≤
      transferLoss h s t f' g' π U + Noise.edits f f' + Noise.edits g g' ∧
    Noise.edits g (f ∘ RowCode.pull C) ≤
      transferLoss h s t f' g' π U + Noise.edits f f' + Noise.edits g g' := by
  let A := (probeFrob h s f').val
  let B := (probeFrob h t g').val
  let D := A - B.submatrix π π
  let i : Q := QuotientGroup.mk 1
  apply both_noisy _ _ _ _ _ _ (fun x => D (fun _ => x) (fun _ => x) ≠ 0)
  · have hr := (basisMap ℂ π * A - B * basisMap ℂ π).rank_submatrix_le_of_finite_width π id
    rw [perm_defect] at hr
    exact (fixed_losses h s t f' g' π).trans (hr.trans (defect_bound _ _ U _))
  intro x hx
  have he : A (fun _ => x) (fun _ => x) = B (π (fun _ => x)) (π (fun _ => x)) :=
    sub_eq_zero.mp (not_not.mp hx)
  have hu : B (π (fun _ => x)) (π (fun _ => x)) ≠ 0 := by
    rw [← he]
    exact (induced_diagonal_ne_zero_iff h s f' _).mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (induced_diagonal_ne_zero_iff h t g' _).mp hu
  have hq := diagonal_match h s t f' g' π i x he
  rw [constantPart,hy] at hq
  obtain ⟨hp,hp'⟩ := hC.evaluate i hy
  rw [hp]
  exact ⟨hq,hp'⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
