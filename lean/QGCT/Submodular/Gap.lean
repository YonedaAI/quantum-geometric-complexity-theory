module

public import QGCT.Submodular.Scale
public import QGCT.Coverage.Exact

/-!
# A strict separation between submodularity and positive coverage

Both sides have identical side conditions on every shared Boolean gate.
Only the form of the potential changes. Every price has dimension-free
natural values in a specified unit. The theorem compares the values
before dividing by the common gate budget, so no rounding is involved.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Balance

theorem width_gap {n : ℕ} (hn : 48 ≤ n) : 4*(40 + 2816*n) < width n := by
  change 4*(40 + 2816*n)+1 ≤ width n
  rw [width_iff]
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    linarith only [ih,Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3)]

open Coverage

/-- A single example exceeds the score of every positive coverage
valuation calibrated to the same budget, over arbitrary finite tests. -/
theorem coverage_gap {n : ℕ} (hn : 48 ≤ n) :
    ∃ (p : SubmodPrice n (budget n)) (f : BooleanFunction n),
      (40 + 2816*n) * budget n < p.value {f} ∧
      ∀ {Ω : Type*} [Fintype Ω] (w : Weights Ω) (A : Ω → Pool n),
        value w A (inputs n) = 0 →
        (∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
          value w A (insert (applyGate o v) (Set.range v)) ≤ value w A (Set.range v) + budget n) →
        value w A {f} < p.value {f} := by
  obtain ⟨p, f, hp⟩ := large_example (n := n) (by omega)
  have hg : (40 + 2816*n) * budget n < p.value {f} := by
    have h := (Nat.mul_lt_mul_of_pos_right (width_gap hn) (budget_pos n)).trans_le hp
    rw [Nat.mul_assoc] at h
    omega
  refine ⟨p, f, hg, ?_⟩
  intro Ω hΩ w A hf hs
  exact lt_of_le_of_lt (ceiling_of_step w A (Nat.cast_nonneg _) hf hs f) (by exact_mod_cast hg)

theorem exact_gap {n : ℕ} (hn : 48 ≤ n) :
    ∃ (p : SubmodPrice n (budget n)) (f : BooleanFunction n),
      ∀ {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (L : MeetLift (BooleanFunction n) K V), L.deficit (inputs n) = 0 →
        (∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
          L.deficit (insert (applyGate o v) (Set.range v)) ≤ L.deficit (Set.range v) + budget n) →
        L.deficit {f} < p.value {f} := by
  obtain ⟨p,f,hp,-⟩ := coverage_gap.{0} hn
  refine ⟨p,f,?_⟩
  intro K hK V hV hM hD L hf hs
  exact lt_of_le_of_lt (L.deficit_ceiling hf hs f) hp

end QGCT.Balance
