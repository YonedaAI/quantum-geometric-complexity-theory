module

public import QGCT.Langlands.ArithmeticDistance

/-!
# Optimal row transport on a marked set

A matching of the two asymmetric differences gives an involution.
This involution fixes every agreement row and exchanges pairs of
disagreements within the same marked slice. Any permutation carrying
one predicate to the other must move at least those rows.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

variable {W L : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
private theorem opposite {f g : W → Bool} {x : W}
    (hx : x ∈ excess f g) : x ∉ excess g f := by
  obtain ⟨_,hf,hg⟩ := mem_filter.mp hx
  simp [excess, hf, hg]

private def exchange {f g : W → Bool} (e : ↥(excess f g) ≃ ↥(excess g f)) (x : W) : W :=
  if hx : x ∈ excess f g then (e ⟨x,hx⟩).val
  else if hy : x ∈ excess g f then (e.symm ⟨x,hy⟩).val else x

private theorem exchange_left {f g : W → Bool} (e : ↥(excess f g) ≃ ↥(excess g f))
    (x : ↥(excess f g)) : exchange e x.val = (e x).val := by
  simp [exchange, x.property]

private theorem exchange_right {f g : W → Bool} (e : ↥(excess f g) ≃ ↥(excess g f))
    (x : ↥(excess g f)) : exchange e x.val = (e.symm x).val := by
  simp [exchange, x.property, opposite x.property]

private theorem exchange_involutive {f g : W → Bool} (e : ↥(excess f g) ≃ ↥(excess g f)) :
    Function.Involutive (exchange e) := by
  intro x
  by_cases hx : x ∈ excess f g
  · let a : ↥(excess f g) := ⟨x,hx⟩
    change exchange e (exchange e a.val) = a.val
    rw [exchange_left, exchange_right, e.symm_apply_apply]
  by_cases hy : x ∈ excess g f
  · let a : ↥(excess g f) := ⟨x,hy⟩
    change exchange e (exchange e a.val) = a.val
    rw [exchange_right, exchange_left, e.apply_symm_apply]
  simp [exchange, hx, hy]

private theorem exchange_matches {f g : W → Bool} (e : ↥(excess f g) ≃ ↥(excess g f)) (x : W) :
    f (exchange e x) = g x := by
  by_cases hx : x ∈ excess f g
  · let a : ↥(excess f g) := ⟨x,hx⟩
    change f (exchange e a.val) = _
    rw [exchange_left, (mem_filter.mp (e a).property).2.2, (mem_filter.mp hx).2.2]
  by_cases hy : x ∈ excess g f
  · let a : ↥(excess g f) := ⟨x,hy⟩
    change f (exchange e a.val) = _
    rw [exchange_right, (mem_filter.mp (e.symm a).property).2.1, (mem_filter.mp hy).2.1]
  simp only [exchange, hx, hy, ↓reduceDIte]
  cases hf : f x <;> cases hg : g x <;> simp [excess, hf, hg] at *

private theorem exchange_fixed {f g : W → Bool} (e : ↥(excess f g) ≃ ↥(excess g f)) (x : W) :
    exchange e x = x ↔ f x = g x := by
  constructor
  · intro he
    exact (congrArg f he.symm).trans (exchange_matches e x)
  · intro he
    have hn : x ∉ excess f g := by simp [excess, he]
    have hm : x ∉ excess g f := by simp [excess, he]
    simp [exchange, hn, hm]

private theorem exchange_preserves {A : Type*} {f g : W → Bool}
    (e : ↥(excess f g) ≃ ↥(excess g f)) (a : W → A)
    (he : ∀ x, a x.val = a (e x).val) (x : W) : a (exchange e x) = a x := by
  by_cases hx : x ∈ excess f g
  · let b : ↥(excess f g) := ⟨x,hx⟩
    change a (exchange e b.val) = _
    rw [exchange_left, ← he]
  by_cases hy : x ∈ excess g f
  · let b : ↥(excess g f) := ⟨x,hy⟩
    change a (exchange e b.val) = _
    rw [exchange_right, he, e.apply_symm_apply]
  simp [exchange, hx, hy]

variable [Fintype L] [DecidableEq L]

omit [Fintype L] in
private theorem count_on_slice (S : Finset L) (U : Finset (L → Bool)) (T : Finset S) :
    jointCount (fun (x : U) (i : S) => x.val i.val) univ T =
      jointCount id U (T.image Subtype.val) := by
  unfold jointCount
  refine card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, forall_mem_image, id_eq]
    exact ⟨x.property,hx⟩
  · intro x _ y _ he
    exact Subtype.ext he
  · intro y hy
    simp only [mem_filter, forall_mem_image, id_eq] at hy
    refine ⟨⟨y,hy.1⟩,?_,rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact hy.2

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

/-- Simultaneous matching with the smallest possible support. -/
theorem InputAgreement.involutive {f g : (L → Bool) → Bool} {d : ℕ}
    (hh : InputAgreement h s t f g d) (S : Finset L) (hS : S.card ≤ d) :
    ∃ e : Equiv.Perm (L → Bool), Function.Involutive e ∧
      ∀ x, f (e x) = g x ∧ (∀ i ∈ S, e x i = x i) ∧ (e x = x ↔ f x = g x) := by
  obtain ⟨e,he⟩ := exists_equiv_of_jointCount_eq
    (fun (x : ↥(excess f g)) (i : S) => x.val i.val)
    (fun (x : ↥(excess g f)) (i : S) => x.val i.val)
    (Fintype.card ↥(excess f g)) Nat.lt_two_pow_self (fun T _ => by
      rw [count_on_slice, count_on_slice]
      exact hh.excess_joint h s t _ ((card_le_card
        (image_subset_iff.mpr fun i _ => i.property)).trans hS))
  refine ⟨(exchange_involutive e).toPerm _, exchange_involutive e, fun x =>
    ⟨exchange_matches e x, ?_, exchange_fixed e x⟩⟩
  intro i hi
  exact exchange_preserves e (fun y => y i) (fun y => congrFun (he y) ⟨i,hi⟩) x

end QGCT.Langlands.Arithmetic
