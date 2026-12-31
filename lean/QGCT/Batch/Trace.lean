module

public import QGCT.Batch.Exchange
public import Mathlib.Data.Multiset.Count

/-!
# Occurrences in a finite execution

A trace records the actual multiset of moves used by a sequential run.
It permits a uniform bound on typical moves with an extra charge for
each exception. Repeated applications of the same move count separately.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical

variable {α : Type*} {R Q : Rules α} {A B : Multiset α} {c d L : ℕ}
  {M : Multiset (Move α)}

inductive Traced (R : Rules α) :
    Multiset α → Multiset α → ℕ → Multiset (Move α) → Prop where
  | refl (A : Multiset α) : Traced R A A 0 0
  | cons (m : Move α) (hm : m ∈ R) (Z : Multiset α)
      {B : Multiset α} {c : ℕ} {M : Multiset (Move α)}
      (rest : Traced R (m.give + Z) B c M) :
      Traced R (m.take + Z) B (m.cost + c) (m ::ₘ M)

theorem Run.trace (u : Run R A B c) : ∃ M, Traced R A B c M := by
  induction u with
  | refl => exact ⟨0, .refl _⟩
  | cons m hm Z _ ih =>
    obtain ⟨M, hu⟩ := ih
    exact ⟨_, .cons m hm Z hu⟩

/-- Number of paid occurrences omitted from the retained move set `Q`. -/
def omitted (Q : Rules α) (M : Multiset (Move α)) : ℕ :=
  M.countP (fun m => m ∉ Q ∧ m.cost ≠ 0)

namespace Traced

theorem run (h : Traced R A B c M) : Run R A B c := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih => exact .cons m hm Z ih

theorem allowed (h : Traced R A B c M) : ∀ m ∈ M, m ∈ R := by
  induction h with
  | refl => simp
  | cons m hm Z _ ih =>
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | hb
    · exact hm
    · exact ih _ hb

theorem cost (h : Traced R A B c M) : (M.map Move.cost).sum = c := by
  induction h with
  | refl => simp
  | cons m hm Z _ ih => simp [ih]

theorem restrict (h : Traced R A B c M) (hq : ∀ m ∈ M, m ∈ Q) : Traced Q A B c M := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih =>
    exact .cons m (hq _ (Multiset.mem_cons_self _ _)) Z
      (ih fun b hb => hq _ (Multiset.mem_cons.mpr (Or.inr hb)))

theorem bound (h : Traced R A B c M) (p : α → ℕ)
    (hf : ∀ m ∈ R, (m.give.map p).sum ≤ (m.take.map p).sum + d*m.cost +
      (if m ∉ Q ∧ m.cost ≠ 0 then L else 0)) :
    (B.map p).sum ≤ (A.map p).sum + d*c + omitted Q M * L := by
  induction h with
  | refl => simp [omitted]
  | cons m hm Z _ ih =>
    have hu := hf m hm
    simp only [Multiset.map_add, Multiset.sum_add] at ih ⊢
    rw [omitted, Multiset.countP_cons, Nat.add_mul, Nat.mul_add]
    unfold omitted at ih
    split <;> split_ifs at hu <;> simp_all only [Nat.one_mul, Nat.zero_mul] <;> omega

end Traced

end QGCT.Batch
