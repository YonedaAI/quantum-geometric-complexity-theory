module

public import QGCT.Gap.SpectrumPrefix

/-!
# Every nontrivial additive submonoid of the naturals has a finite presentation

Take a positive step in the submonoid. For each residue
that occurs, use its least representative together with
the step itself. The associated addition system has exactly
the specified set of feasible scales.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

structure Law (S : ℕ → Prop) : Prop where
  zero : S 0
  add : ∀ {n m}, S n → S m → S (n+m)
  positive : ∃ n, 0 < n ∧ S n

namespace Law

variable {S : ℕ → Prop} (h : Law S)

def first (S : ℕ → Prop) (r : Fin n) :=
  if he : ∃ a, S a ∧ a % n = r.val then Nat.find he else 0

theorem first_le (r : Fin n) (ha : S b) (he : b % n = r.val) :
    first S r ≤ b ∧ first S r % n = r.val := by
  have ht : ∃ a, S a ∧ a % n = r.val := ⟨b,ha,he⟩
  rw [first,dite_eq_left ht]
  exact ⟨Nat.find_min' ht ⟨ha,he⟩,(Nat.find_spec ht).2⟩

include h

theorem first_mem (r : Fin n) : S (first S r) := by
  unfold first
  split
  · rename_i he
    exact (Nat.find_spec he).1
  exact h.zero

theorem multiple (ha : S n) (k : ℕ) : S (n*k) := by
  induction k with
  | zero => simpa using h.zero
  | succ k ih => rw [Nat.mul_succ]; exact h.add ih ha

theorem sum (s : Finset I) (a : I → ℕ) (ha : ∀ i, S (a i)) :
    S (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact h.add (ha _) ih

theorem basis : ∃ n : ℕ, ∃ a : Option (Fin n) → ℕ,
    ∀ N, S N ↔ ∃ q : Option (Fin n) → ℕ, (∑ i, a i * q i) = N := by
  obtain ⟨d,hd,hs⟩ := h.positive
  let a : Option (Fin d) → ℕ := fun i => i.elim d (first S)
  refine ⟨d,a,fun N => ⟨?_,?_⟩⟩
  · intro hN
    let r : Fin d := ⟨N%d,Nat.mod_lt _ hd⟩
    obtain ⟨he,hf⟩ := first_le r hN rfl
    let q : Option (Fin d) → ℕ :=
      fun i => i.elim (N/d-first S r/d) (fun j => if j = r then 1 else 0)
    refine ⟨q,?_⟩
    rw [Fintype.sum_option]
    have ht : ∑ j : Fin d, a (some j) * q (some j) = first S r := by
      simp [a,q,mul_ite]
    rw [ht]
    change d*(N/d-first S r/d)+first S r = N
    rw [Nat.mul_sub]
    change first S r % d = N%d at hf
    have := Nat.div_add_mod (first S r) d
    have := Nat.div_add_mod N d
    omega
  rintro ⟨q,rfl⟩
  apply h.sum
  intro i
  apply h.multiple
  cases i
  · exact hs
  exact h.first_mem _

theorem system :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (A : System V E),
      A.Positive ∧ ∀ N, A.Accepts N ↔ S N := by
  obtain ⟨d,a,ha⟩ := h.basis
  refine ⟨_,_,inferInstance,inferInstance,chain (owner a),?_,fun N =>
    (representation a N).trans (ha N).symm⟩
  obtain ⟨N,hN,hs⟩ := h.positive
  exact ⟨N,hN,(representation a N).mpr ((ha N).mp hs)⟩

end Law

end QGCT.Gap.Cover.Spectrum
