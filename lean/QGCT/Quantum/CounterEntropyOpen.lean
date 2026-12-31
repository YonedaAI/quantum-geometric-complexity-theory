module

public import QGCT.Quantum.CounterEntropyGenuine

/-!
# An earlier open pair toggles exactly one operand
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {P Q : (J → Bool) → Bool} {i j : J}
    {a a' : J → Bool} {b : Bool} {A B S : Finset J}

variable [Fintype J]

variable {f : BooleanFunction n} {T : Test f J} {C : Circuit signature n 1}

variable [NeZero n]

omit [Fintype J] [NeZero n] in
lemma early_lt (p : Pulse.Paired T) (j : J) : early T j < late T j := by
  rcases order T j with h|h <;> rw [h.2]
  · exact lt_of_le_of_ne (min_le_right _ _) (by rw [h.1];exact p.1 _ _)
  exact lt_of_le_of_ne (min_le_left _ _) (by rw [h.1];exact (p.1 _ _).symm)

omit [Fintype J] [NeZero n] in
lemma locus (p : Pulse.Paired T) {u : Fin n}
    (he : T.row (Echo.flip a i) u ≠ T.row a u) :
    u = early T i ∨ u = late T i := by
  obtain ⟨t,ht,ht'⟩ := p.2 _ _ _ he
  have e : t = i := by_contra fun et => ht (flip_other _ et)
  subst t
  exact endpoints _ _ _ ht'

omit [Fintype J] in
lemma open_fork (p : Pulse.Paired T)
    (hp : ∀ i ∈ A, early T i < early T j ∧ early T j < late T i) :
    Fork (prior (early T j) ∘ T.row) (bit (early T j) ∘ T.row) A j := by
  constructor
  · intro i hi x
    obtain ⟨h₁,h₂⟩ := hp _ hi
    have he : ∀ u : Fin n, u.val ≤ (early T j).val → u ≠ early T i →
        T.row (Echo.flip x i) u = T.row x u := by
      intro u hu hn
      by_contra e
      exact (not_lt_of_ge hu) ((locus p e).resolve_left hn ▸ h₂)
    exact ⟨scan_detect (early T j).isLt.le (early T i) h₁
      (early_change p (by simp)) (fun u hu => he u hu.le),he _ le_rfl h₁.ne'⟩
  intro x
  refine ⟨scan_equal (early T j).isLt.le ?_,early_change p (by simp)⟩
  intro u hu
  by_contra e
  rcases locus p e with rfl|rfl
  · exact (lt_irrefl _ hu)
  exact (early_lt p j).asymm hu


end QGCT.Quantum.CounterEntropy
