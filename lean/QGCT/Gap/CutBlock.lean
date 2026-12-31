module

public import QGCT.Gap.CutPivot

/-!
# Batch charges for a block of locally exposed variables

At each step the free variable under test must still be essential,
and both next states must be nonconstant. The branch estimate is
rounded before the next step. The states at the leaves may project
to a smaller problem with an additional coverage charge.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

variable {N c : ℕ} {I X : Type*} [DecidableEq I] {D : Finset I}
  {F : Finset I → X → BooleanFunction n} {v : I → Fin n}

structure Exposure (D : Finset I) (v : I → Fin n)
    (F : Finset I → X → BooleanFunction n) : Prop where
  live : ∀ A ⊆ D, ∀ x, Function.Surjective (F A x)
  relevant : ∀ A ⊆ D, ∀ x, ∀ i ∈ D \ A, Uses (F A x) (v i)
  next : ∀ A ⊆ D, ∀ x, ∀ i ∈ D \ A, ∀ b, ∃ y,
    (F A x) ∘ pin (v i) b = F (insert i A) y

theorem Exposure.partial (h : Exposure D v F) (hd : ∀ x, Bound (F D x) N c)
    {A : Finset I} (ha : A ⊆ D) (x : X) :
    Bound (F A x) N (c+(D \ A).card*((3*N+1)/2)) := by
  by_cases eq : A = D
  · subst A; simpa using hd x
  obtain ⟨i,hi,hn⟩ := (ssubset_iff_of_subset ha).mp (ssubset_of_subset_of_ne ha eq)
  have hc : (D \ A).card = (D \ insert i A).card + 1 := by
    rw [card_sdiff_of_subset ha,card_sdiff_of_subset (insert_subset hi ha),card_insert_of_notMem hn]
    have := card_lt_card (ssubset_iff_of_subset ha |>.mpr ⟨i,hi,hn⟩)
    omega
  rw [hc,Nat.succ_mul,← Nat.add_assoc]
  have he : i ∈ D \ A := mem_sdiff.mpr ⟨hi,hn⟩
  apply Bound.round (h.relevant A ha x i he)
  · intro b
    obtain ⟨y,hy⟩ := h.next A ha x i he b
    rw [hy]
    exact h.live _ (insert_subset hi ha) y
  intro b
  obtain ⟨y,hy⟩ := h.next A ha x i he b
  rw [hy]
  exact Exposure.partial h hd (insert_subset hi ha) y
termination_by (D \ A).card
decreasing_by omega

theorem Exposure.bound (h : Exposure D v F) (hd : ∀ x, Bound (F D x) N c) (x : X) :
    Bound (F ∅ x) N (c+D.card*((3*N+1)/2)) := by
  simpa only [sdiff_empty] using h.partial hd (empty_subset _) x

end QGCT.Gap.Slices.Cut
