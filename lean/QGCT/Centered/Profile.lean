module

public import QGCT.Refinement.Barrier

/-!
# Matched label cycles and optimal corrections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Matrix QGCT.Transport QGCT.GeometricComplexity
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
variable {I J T : Type*} {F G : I → J}

/-- Labelled cycles of lengths t and 2t. A height increases by one
modulo the current length, which can be read at either endpoint. -/
structure Clock (t : ℕ) (F G : I → J) where
  pos : 0 < t
  move : Equiv.Perm I
  link : ∀ i, F i = G (move i)
  long : J → Prop
  constant : ∀ i, long (F i) ↔ long (G i)
  height : J → ℕ
  high : ∀ i, long (F i) →
    height (F i) < 2*t ∧ height (G i) = (height (F i)+1)%(2*t) ∧ (move^(2*t)) i = i
  low : ∀ i, ¬long (F i) →
    height (F i) < t ∧ height (G i) = (height (F i)+1)%t ∧ (move^t) i = i

namespace Clock

variable {t : ℕ} (c : Clock t F G)

def period (i : I) := if c.long (F i) then 2*t else t

lemma moved (i : I) : c.long (F (c.move i)) ↔ c.long (F i) := by
  rw [c.constant,← c.link]

lemma period_step (i : I) : c.period (c.move i) = c.period i := by
  simp only [period,c.moved]

lemma division (i : I) : 0 < c.period i ∧ c.period i ∣ 2*t := by
  have h := c.pos
  unfold period
  split
  · exact ⟨by omega,dvd_refl _⟩
  · exact ⟨h,dvd_mul_left _ _⟩

lemma data (i : I) : c.height (F i) < c.period i ∧
    c.height (G i) = (c.height (F i)+1)%c.period i ∧ (c.move^c.period i) i = i := by
  unfold period
  split
  · exact c.high _ ‹_›
  · exact c.low _ ‹_›

lemma height_mod (i : I) (r : ℕ) :
    c.height (F ((c.move^r) i)) + r ≡ c.height (F i) [MOD c.period i] := by
  induction r generalizing i with
  | zero => exact Nat.ModEq.refl _
  | succ r ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,← add_assoc]
    have he := ih (c.move i)
    rw [c.period_step] at he
    apply (he.add_right 1).trans
    have hg := (c.data (c.move i)).2.1
    rw [← c.link,c.period_step] at hg
    exact (Nat.mod_modEq (c.height (F (c.move i)) + 1) (c.period i)).symm.trans
      (by rw [← hg])

theorem exact_period (i : I) (r : ℕ) :
    (c.move ^ r) i = i ↔ c.period i ∣ r := by
  constructor
  · intro he
    have hh := c.height_mod i r
    rw [he] at hh
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel
      (Nat.ModEq.refl (c.height (F i))) (by simpa only [add_zero] using hh))
  · rintro ⟨k,rfl⟩
    rw [pow_mul]
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,Equiv.Perm.mul_apply,(c.data i).2.2,ih]

end Clock
end QGCT.Centered
