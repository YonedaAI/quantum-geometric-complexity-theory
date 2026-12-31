module

public import QGCT.Pairing.Select

/-!
# One parity evaluation suffices for a threshold
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Pairing

open Langlands.Arithmetic Alignment
variable {I : Type*} [LinearOrder I] [Fintype I] {o i j : I} {g : I → Bool}

/-- Surviving weight spaces for one product of coordinate involutions. -/
def survivors (o : I) (g : I → Bool) (S : Finset I) : Finset I :=
  (rows o).filter fun i => walsh g S = walsh (reference o g i) S

theorem survives (o : I) (g : I → Bool) (S : Finset I) :
    matched o g ⊆ survivors o g S := by
  intro i hi
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h, congrArg (walsh · S) h'⟩

theorem survives_all (o : I) (g : I → Bool) (i : I) :
    (∀ S, i ∈ survivors o g S) ↔ i ∈ matched o g := by
  refine ⟨fun h => ?_, fun h S => survives _ _ _ h⟩
  refine mem_filter.mpr ⟨(mem_filter.mp (h ∅)).1, ?_⟩
  ext j
  have hh := (mem_filter.mp (h {j})).2
  cases e : g j <;> cases e' : reference o g i j <;> first | rfl | norm_num [walsh,phaseSign,e,e'] at hh

theorem trace_count (o : I) (g : I → Bool) (S : Finset I) :
    tracePair o g S = 2 * ((survivors o g S).card : ℂ) - (rows o).card := by
  have h (i : I) : walsh g S * walsh (reference o g i) S =
      2 * (if walsh g S = walsh (reference o g i) S then 1 else 0) - 1 := by
    rcases sq_eq_one_iff.mp (walsh_sq g S) with h₁ | h₁ <;>
      rcases sq_eq_one_iff.mp (walsh_sq (reference o g i) S) with h₂ | h₂ <;>
      norm_num [h₁,h₂]
  rw [tracePair,mul_sum]
  simp only [h,sum_sub_distrib,← mul_sum, ← sum_filter,sum_const,
    nsmul_eq_mul,mul_one,survivors]

theorem hits (ho : g o = false) (S : Finset I) (h : ∃ j, g j = true) :
    (survivors o g S).Nonempty := by
  have he : (matched o g).Nonempty := by rw [matched_eq ho, ite_eq_left h]; simp
  exact he.mono (survives _ _ S)

theorem no_hit (o : I) (S : Finset I) (i : I) :
    i ∈ survivors o (fun _ => false) S ↔ i ≠ o ∧ i ∉ S := by
  simp only [survivors, mem_filter, in_rows]
  refine and_congr_right fun hi => ?_
  have he : walsh (reference o (fun _ => false) i) S =
      ∏ j ∈ S, (if j = i then (-1 : ℂ) else 1) := by
    simp [walsh,reference,hi,phaseSign]
  rw [he]
  by_cases h : i ∈ S <;> norm_num [walsh,phaseSign,prod_ite_eq',h]

theorem universal (o : I) (S : Finset I) :
    (∀ g : I → Bool, g o = false →
      ((survivors o g S).Nonempty ↔ ∃ j, g j = true)) ↔ rows o ⊆ S := by
  constructor
  · intro h i hi
    by_contra he
    obtain ⟨j,hj⟩ := (h (fun _ => false) rfl).mp ⟨i,(no_hit o S i).mpr ⟨in_rows.mp hi,he⟩⟩
    contradiction
  · intro h g ho
    refine ⟨?_, hits ho S⟩
    rintro ⟨i,hi⟩
    by_contra! he
    have e : g = fun _ => false := funext fun j => Bool.eq_false_iff.mpr (he j)
    rw [e,no_hit] at hi
    exact hi.2 (h (in_rows.mpr hi.1))
end QGCT.Pairing
