module

public import QGCT.Batch.Duality
public import Mathlib.Order.Lattice.Nat

/-!
# Preparing, repeating, and disposing of a reserve

A system with accessible states can prepare any finite reserve. A
zero-cost reset returns each reserve entry to the source, and the source
can then be converted to a target. Any remainder after performing whole
batches is converted directly. All of these costs are included, including
when the specified batch size is smaller than the reserve itself.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

variable {α : Type*} {R : Rules α} {s t : α} {p : α → ℚ}

structure Access (R : Rules α) (s : α) : Prop where
  prepare (a : α) : ∃ c, Run R {s} {a} c
  reset (a : α) : Run R {a} {s} 0

namespace Access

theorem prepare_many (h : Access R s) (Z : Multiset α) :
    ∃ c, Run R (Z.card • {s}) Z c := by
  induction Z using Multiset.induction_on with
  | empty => exact ⟨0, by simp only [Multiset.card_zero, zero_nsmul]; exact .refl _⟩
  | cons a Z ih =>
    obtain ⟨c, hc⟩ := h.prepare a
    obtain ⟨d, hd⟩ := ih
    rw [Multiset.card_cons, succ_nsmul', ← Multiset.singleton_add]
    exact ⟨_, hc.add hd⟩

theorem reset_many (h : Access R s) (Z : Multiset α) :
    Run R Z (Z.card • {s}) 0 := by
  induction Z using Multiset.induction_on with
  | empty => simp only [Multiset.card_zero, zero_nsmul]; exact .refl _
  | cons a Z ih =>
    rw [Multiset.card_cons, succ_nsmul', ← Multiset.singleton_add]
    exact (h.reset a).add ih

theorem finish_many (h : Access R s) (Z : Multiset α) (t : α) :
    ∃ c, Run R Z (Z.card • {t}) c := by
  obtain ⟨c, hc⟩ := h.prepare t
  exact ⟨_, (h.reset_many Z).trans (hc.smul _)⟩

end Access

namespace Run

variable {Z : Multiset α} {k c : ℕ}

/-- The reserve is carried from one batch to the next, never replicated. -/
theorem iterate (h : Run R (Z + k • {s}) (Z + k • {t}) c) (m : ℕ) :
    Run R (Z + (m*k) • {s}) (Z + (m*k) • {t}) (m*c) := by
  induction m with
  | zero => simp only [zero_mul, zero_nsmul]; exact .refl _
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul, add_nsmul, add_nsmul, ← add_assoc, ← add_assoc]
    have hu := h.right ((m*k) • {t})
    rw [add_right_comm Z, add_right_comm Z (k • {t})] at hu
    exact (ih.right (k • {s})).trans hu

theorem filled {a b : ℕ} (h : Run R (Z + k • {s}) (Z + k • {t}) c)
    (ha : Run R (Z.card • {s}) Z a) (hb : Run R Z (Z.card • {t}) b) (m : ℕ) :
    Run R ((Z.card + m*k) • {s}) ((Z.card + m*k) • {t}) (a + m*c + b) := by
  rw [add_nsmul, add_nsmul]
  exact ((ha.right _).trans (h.iterate m)).trans (hb.right _)

end Run

/-- Minimum expenditure. The separate `Access` hypothesis provides a
witness for the set whose infimum is taken. -/
def cost (R : Rules α) (s t : α) (N : ℕ) : ℕ :=
  sInf {c | Run R (N • {s}) (N • {t}) c}

theorem cost_le {N c : ℕ} (h : Run R (N • {s}) (N • {t}) c) : cost R s t N ≤ c :=
  Nat.sInf_le (s := {d | Run R (N • {s}) (N • {t}) d}) h

theorem cost_spec (h : Access R s) (t : α) (N : ℕ) :
    Run R (N • {s}) (N • {t}) (cost R s t N) := by
  obtain ⟨c, hc⟩ := h.prepare t
  exact Nat.sInf_mem (s := {d | Run R (N • {s}) (N • {t}) d}) ⟨N*c, hc.smul N⟩

theorem cost_subadd (h : Access R s) (t : α) (M N : ℕ) :
    cost R s t (M + N) ≤ cost R s t M + cost R s t N := by
  apply cost_le
  rw [add_nsmul, add_nsmul]
  exact (cost_spec h t M).add (cost_spec h t N)

theorem cost_lower (h : Access R s) (hp : Feasible R p) (t : α) (N : ℕ) :
    (N : ℚ) * (p t - p s) ≤ cost R s t N := by
  have he := (cost_spec h t N).sound hp
  simp only [load_smul, load_single] at he
  linarith

/-- Every batch size admits a run with at most a constant additive cost
on top of the exact optimum times the number of targets. -/
theorem Optimal.bounded_overhead (ho : Optimal R s t p) (h : Access R s) :
    ∃ C : ℕ, ∀ N : ℕ, (cost R s t N : ℚ) ≤ N * (p t - p s) + C := by
  obtain ⟨Z, k, c, hk, hr, he⟩ := ho.certificate
  obtain ⟨a, ha⟩ := h.prepare_many Z
  obtain ⟨b, hb⟩ := h.finish_many Z t
  obtain ⟨d, hd⟩ := h.prepare t
  let C := a + b + (Z.card + k) * d
  refine ⟨C, fun N => ?_⟩
  suffices ∃ m, m * k ≤ N ∧ cost R s t N ≤ m * c + C by
    obtain ⟨m, hm, hu⟩ := this
    have ht : (cost R s t N : ℚ) ≤ m * (c : ℚ) + C := by exact_mod_cast hu
    have hn : (m : ℚ) * k ≤ N := by exact_mod_cast hm
    rw [← he, ← mul_assoc] at ht
    exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_right hn ho.nonneg) _)
  by_cases hN : N < Z.card
  · refine ⟨0, by simp, ?_⟩
    have hl := Nat.mul_le_mul_right d (show N ≤ Z.card + k by omega)
    exact (cost_le (hd.smul N)).trans (by unfold C; omega)
  let m := (N - Z.card) / k
  let j := (N - Z.card) % k
  have hj : j < k := Nat.mod_lt _ hk
  have hn : m * k + j = N - Z.card := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hsum : Z.card + m*k + j = N := by omega
  refine ⟨m, by omega, ?_⟩
  have hu := cost_subadd h t (Z.card + m*k) j
  rw [hsum] at hu
  have h₁ := cost_le (hr.filled ha hb m)
  have h₂ := cost_le (hd.smul j)
  have h₃ := Nat.mul_le_mul_right d (show j ≤ Z.card + k by omega)
  unfold C
  omega

end QGCT.Batch
