module

public import QGCT.Masking.Rigidity

/-!
# The nonzero difference support of a Boolean truth table

At displacement zero the pair count is the acceptance count. Every
other displacement contributes an even count, and the total mass is
the square of the acceptance count. The support away from zero thus
requires at most one query for each unordered pair of accepting inputs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

variable {n : ℕ}

def origin (n : ℕ) : BitString n := fun _ => false

@[simp] theorem shift_origin (x : BitString n) : shift (origin n) x = x := by
  funext; simp [origin,shift]

@[simp] theorem shift_self (x : BitString n) : shift x x = origin n := by
  funext; simp [origin,shift]

@[simp] theorem shift_twice (a x : BitString n) : shift a (shift a x) = x := by
  funext; simp [shift]

theorem shift_comm (a x : BitString n) : shift a x = shift x a := by
  funext; simp [shift,Bool.xor_comm]

def pairCount (f : BooleanFunction n) (v : BitString n) : ℕ :=
  #{x | f x = true ∧ f (shift v x) = true}

def differences (f : BooleanFunction n) : Finset (BitString n) :=
  univ.filter fun v => v ≠ origin n ∧ 0 < pairCount f v

@[simp] theorem mem_differences (f : BooleanFunction n) (v : BitString n) :
    v ∈ differences f ↔ v ≠ origin n ∧ 0 < pairCount f v := by
  simp [differences]

@[simp] theorem pairCount_origin (f : BooleanFunction n) :
    pairCount f (origin n) = Phase.count f := by
  simp [pairCount,Phase.count,Quantum.accepting]

theorem pairCount_le (f : BooleanFunction n) (v : BitString n) :
    pairCount f v ≤ Phase.count f :=
  card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩

theorem pairCount_even (f : BooleanFunction n) {v : BitString n} (hv : v ≠ origin n) :
    Even (pairCount f v) := by
  obtain ⟨i,hi⟩ : ∃ i, v i = true := by
    by_contra! he
    exact hv (funext fun i => by simp [origin,he i])
  let s := univ.filter fun x => f x = true ∧ f (shift v x) = true
  have he : (s.filter fun x => x i = true).card = (s.filter fun x => ¬ x i = true).card := by
    apply card_equiv (translate v)
    intro x
    have ht : shift v x i = !(x i) := by simp [shift,hi]
    simp [s,ht,and_comm]
  have hc := card_filter_add_card_filter_not (s := s) (fun x => x i = true)
  exact ⟨_,(he ▸ hc.symm : s.card = _ + _)⟩

theorem pairCount_sum (f : BooleanFunction n) :
    ∑ v, pairCount f v = Phase.count f * Phase.count f := by
  have he (v : BitString n) : pairCount f v =
      ∑ x, (if f x = true then 1 else 0) * (if f (shift v x) = true then 1 else 0) := by
    simp [pairCount,← ite_and,and_comm]
  have hs (x : BitString n) :
      ∑ v, (if f (shift v x) = true then 1 else 0) = Phase.count f := by
    rw [sum_boole,Nat.cast_id]
    apply card_equiv (translate x)
    intro v
    simp [Quantum.accepting,shift_comm x v]
  simp only [he]
  rw [sum_comm]
  simp only [← mul_sum,hs,← sum_mul,sum_boole,Nat.cast_id,Phase.count,Quantum.accepting]

theorem differences_sum (f : BooleanFunction n) :
    ∑ v ∈ differences f, pairCount f v = Phase.count f * (Phase.count f - 1) := by
  have hs : ∑ v ∈ insert (origin n) (differences f), pairCount f v = ∑ v, pairCount f v := by
    apply sum_subset (subset_univ _)
    intro v _ h
    simp at h
    exact h.2 h.1
  rw [sum_insert (by simp),pairCount_origin,pairCount_sum] at hs
  rw [Nat.mul_sub_left_distrib,mul_one]
  omega

theorem differences_card (f : BooleanFunction n) :
    (differences f).card ≤ (Phase.count f).choose 2 := by
  rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide),← differences_sum]
  have hh (v : BitString n) (hv : v ∈ differences f) : 2 ≤ pairCount f v := by
    obtain ⟨hn,hp⟩ := (mem_differences f v).mp hv
    obtain ⟨t,ht⟩ := pairCount_even f hn
    omega
  simpa using sum_le_sum hh

end QGCT.Masking
