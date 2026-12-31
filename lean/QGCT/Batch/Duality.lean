module

public import QGCT.Batch.Elimination
public import Mathlib.Data.Fintype.EquivFin

/-!
# Rational duality for finite exchange systems

After all state variables have been eliminated, every remaining row is a
bound of the form `k r ≤ c`. Reachability guarantees that at least one
row has strictly positive multiplicity. Taking the smallest such ratio
gives both an attaining rational price and a reserve-restoring execution
at exactly the same ratio.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Finset

variable {α : Type*}

namespace Row

def initial (R : Rules α) (s t : α) : System α :=
  insert (objective s t) (R.image base)

theorem initial_certified (R : Rules α) (s t : α) :
    ∀ l ∈ initial R s t, Certified R s t l := by
  intro l hl
  rcases mem_insert.mp hl with rfl | h
  · exact Certified.of_objective _ _ _
  obtain ⟨m, hm, rfl⟩ := mem_image.mp h
  exact Certified.of_base hm

theorem initial_sat (R : Rules α) (s t : α) (p : α → ℚ) (r : ℚ) :
    Sat (initial R s t) p r ↔ Feasible R p ∧ r ≤ p t - p s := by
  constructor
  · intro h
    constructor
    · intro m hm
      have hu := h (base m) (mem_insert_of_mem (mem_image_of_mem _ hm))
      simpa only [eval, base, Nat.cast_zero, zero_mul, add_zero, sub_nonpos] using hu
    · have hu := h _ (mem_insert_self _ _)
      simp only [eval, objective, load_single, Nat.cast_zero, Nat.cast_one] at hu
      linarith
  · rintro ⟨hp, hr⟩ l hl
    rcases mem_insert.mp hl with rfl | h
    · simp only [eval, objective, load_single, Nat.cast_zero, Nat.cast_one]
      linarith
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    simpa only [eval, base, Nat.cast_zero, zero_mul, add_zero, sub_nonpos] using hp m hm

theorem reduce [Finite α] (R : Rules α) (s t : α) :
    ∃ C : System α, (∀ l ∈ C, Certified R s t l ∧ l.give = l.take) ∧
      ∀ r : ℚ, (∀ l ∈ C, (l.tests : ℚ) * r ≤ l.cost) ↔
        ∃ p, Feasible R p ∧ r ≤ p t - p s := by
  let := Fintype.ofFinite α
  obtain ⟨C, hc, hz, hu⟩ := eliminate R s t _ (initial_certified R s t) univ
  have he (l : Row α) (hl : l ∈ C) := balanced fun x => hz l hl x (mem_univ _)
  refine ⟨C, fun l hl => ⟨hc l hl, he l hl⟩, fun r => ?_⟩
  simp_rw [← initial_sat]
  change _ ↔ Possible (initial R s t) r
  rw [← hu r]
  constructor
  · intro h
    refine ⟨fun _ => 0, fun l hl => ?_⟩
    rw [eval, he l hl]
    linarith [h l hl]
  · rintro ⟨p, hp⟩ l hl
    have ht := hp l hl
    rw [eval, he l hl] at ht
    linarith

end Row

/-- One price and one finite certificate of its optimality. -/
structure Optimal (R : Rules α) (s t : α) (p : α → ℚ) : Prop where
  feasible : Feasible R p
  certificate : ∃ (Z : Multiset α) (k c : ℕ), 0 < k ∧
    Run R (Z + k • {s}) (Z + k • {t}) c ∧ (k : ℚ) * (p t - p s) = c

namespace Optimal

variable {R : Rules α} {s t : α} {p : α → ℚ}

theorem greatest (h : Optimal R s t p) {q : α → ℚ} (hq : Feasible R q) :
    q t - q s ≤ p t - p s := by
  obtain ⟨_, k, _, hk, hr, he⟩ := h.certificate
  have hm := hr.reserve_bound hq
  rw [← he] at hm
  exact le_of_mul_le_mul_left hm (by exact_mod_cast hk)

theorem nonneg (h : Optimal R s t p) : 0 ≤ p t - p s := by
  obtain ⟨_, k, c, hk, _, he⟩ := h.certificate
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < k by exact_mod_cast hk)
  rw [mul_zero, he]
  positivity

end Optimal

/-- Finite rational duality, without a closure assumption on a cone.
Only a single execution from `s` to `t` is needed for finiteness. -/
theorem optimal_exists [Finite α] (R : Rules α) (s t : α)
    (hr : ∃ c, Run R {s} {t} c) : ∃ p, Optimal R s t p := by
  obtain ⟨c, hrun⟩ := hr
  obtain ⟨C, hc, hu⟩ := Row.reduce R s t
  let D := C.filter fun l => 0 < l.tests
  have hd : D.Nonempty := by
    by_contra h
    have hz (l : Row α) (hl : l ∈ C) : l.tests = 0 := by
      by_contra ht
      exact h ⟨l, mem_filter.mpr ⟨hl, Nat.pos_of_ne_zero ht⟩⟩
    obtain ⟨p, hp, hp'⟩ := (hu ((c : ℚ) + 1)).mp (fun l hl => by
      rw [hz l hl, Nat.cast_zero, zero_mul]
      positivity)
    have he := hrun.sound hp
    rw [load_single, load_single] at he
    linarith
  obtain ⟨l, hl, hmin⟩ := D.exists_min_image (fun m => (m.cost : ℚ) / m.tests) hd
  obtain ⟨hl', hk⟩ := mem_filter.mp hl
  have hk' : (0 : ℚ) < l.tests := by exact_mod_cast hk
  have hv : ∀ m ∈ C, (m.tests : ℚ) * ((l.cost : ℚ) / l.tests) ≤ m.cost := by
    intro m hm
    rcases Nat.eq_zero_or_pos m.tests with he | hpos
    · rw [he, Nat.cast_zero, zero_mul]
      positivity
    rw [mul_comm]
    exact (le_div_iff₀ (show (0 : ℚ) < m.tests by exact_mod_cast hpos)).mp
      (hmin m (mem_filter.mpr ⟨hm, hpos⟩))
  obtain ⟨p, hp, hm⟩ := (hu _).mp hv
  obtain ⟨hc₀, hc₁⟩ := hc l hl'
  obtain ⟨Z, hr⟩ := hc₀.reserve hc₁
  refine ⟨p, hp, Z, l.tests, l.cost, hk, hr, le_antisymm (hr.reserve_bound hp) ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hk').mp hm

end QGCT.Batch
