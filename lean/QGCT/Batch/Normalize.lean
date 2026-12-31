module

public import QGCT.Batch.Pools

/-!
# Normalizing rational exchange prices

Subtracting the empty-pool value makes the price nonnegative and free on
the input pool. A finite common denominator then gives exactly the integer
units of `SubmodPrice`. No rounding is used in either direction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical BigOperators
open Cslib Cslib.Circuits Finset

variable {n b : ℕ}

/-- Exact price in units of the gate budget. -/
def score (p : SubmodPrice n b) (S : Pool n) : ℚ := (p.value S : ℚ) / b

@[simp] theorem score_empty (p : SubmodPrice n b) : score p ∅ = 0 := by
  have h : p.value ∅ = 0 :=
    Nat.eq_zero_of_le_zero ((p.mono (Set.empty_subset _)).trans p.free.le)
  rw [score, h, Nat.cast_zero, zero_div]

theorem score_feasible (p : SubmodPrice n b) (hb : 0 < b) : Feasible (rules n) (score p) := by
  have h : (0 : ℚ) < b := by exact_mod_cast hb
  apply (feasible_iff _).mpr
  constructor
  · rw [score_empty, score, p.free, Nat.cast_zero, zero_div]
  · intro S T hs
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (p.mono hs)) h.le
  · intro S T
    simp only [score, ← add_div]
    apply div_le_div_of_nonneg_right _ h.le
    exact_mod_cast p.submod S T
  · intro S o v hv
    have he : (p.value (insert (applyGate o v) S) : ℚ) ≤ p.value S + (b : ℚ) :=
      by exact_mod_cast p.step S o v hv
    simpa only [score, add_div, div_self h.ne'] using div_le_div_of_nonneg_right he h.le

/-- Clear all denominators at once on a finite domain. -/
theorem common_denominator {α : Type*} [Fintype α] (q : α → ℚ) (hq : ∀ a, 0 ≤ q a) :
    ∃ b : ℕ, 0 < b ∧ ∃ w : α → ℕ, ∀ a, (w a : ℚ) = (b : ℚ) * q a := by
  let b := ∏ a, (q a).den
  have hb : 0 < b := Finset.prod_pos fun a _ => (q a).den_pos
  have hw (a : α) : ∃ m : ℕ, (m : ℚ) = (b : ℚ) * q a := by
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun x => (q x).den) (Finset.mem_univ a)
    change b = _ at hd
    refine ⟨(q a).num.toNat * d, ?_⟩
    have hn : ((q a).num.toNat : ℚ) = (q a).num := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq a))]
    rw [hd, Nat.cast_mul, Nat.cast_mul, hn, ← Rat.den_mul_eq_num]
    ring
  choose w he using hw
  exact ⟨b, hb, w, he⟩

theorem realize {p : Pool n → ℚ} (h : Feasible (rules n) p) :
    ∃ b : ℕ, 0 < b ∧ ∃ P : SubmodPrice n b, ∀ S, score P S = p S - p ∅ := by
  have hp := (feasible_iff p).mp h
  obtain ⟨b, hb, w, hw⟩ := common_denominator (fun S => p S - p ∅)
    (fun S => sub_nonneg.mpr (hp.mono (Set.empty_subset S)))
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hm : Monotone w := by
    intro S T ht
    apply Rat.natCast_le_natCast.mp
    rw [hw, hw]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hp.mono ht) le_rfl) hb'.le
  have hf : w (inputs n) = 0 := by
    apply Nat.cast_injective (R := ℚ)
    rw [hw, le_antisymm hp.free (hp.mono (Set.empty_subset _)), sub_self, mul_zero, Nat.cast_zero]
  have hu (S T : Pool n) : w (S ∪ T) + w (S ∩ T) ≤ w S + w T := by
    apply Rat.natCast_le_natCast.mp
    simp only [Nat.cast_add, hw]
    linarith [mul_le_mul_of_nonneg_left (hp.square S T) hb'.le]
  have hg (S : Pool n) (o : Boolean.Op)
      (v : Fin (Boolean.signature.Arity o) → BooleanFunction n) (hv : ∀ j, v j ∈ S) :
      w (insert (applyGate o v) S) ≤ w S + b := by
    apply Rat.natCast_le_natCast.mp
    simp only [Nat.cast_add, hw]
    linarith [mul_le_mul_of_nonneg_left (hp.step S o v hv) hb'.le]
  refine ⟨b, hb, ⟨w, hm, hf, hu, hg⟩, fun S => ?_⟩
  change (w S : ℚ) / b = _
  rw [hw, mul_div_cancel_left₀ _ hb'.ne']

/-- Every target pool has an exact maximizing price in integer units
with a positive budget, accompanied by an operational certificate. -/
theorem optimal_price (T : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, Optimal (rules n) ∅ T (score p) := by
  obtain ⟨q, hq⟩ := optimal_exists (rules n) ∅ T ((access n).prepare T)
  obtain ⟨b, hb, p, hp⟩ := realize hq.feasible
  obtain ⟨Z, k, c, hk, hr, he⟩ := hq.certificate
  exact ⟨b, hb, p, score_feasible p hb, Z, k, c, hk, hr, by rw [score_empty, sub_zero, hp, he]⟩

end QGCT.Batch
