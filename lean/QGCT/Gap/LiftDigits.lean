module

public import QGCT.Gap.ColorUniversality
public import QGCT.Voting.Batch

/-!
# Binary counters for the actual shared Boolean gate model

The extra coordinates will encode the complementary weight of a
word. First record order, complement and range properties of the
binary value map.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r : ℕ}

def value : (r : ℕ) → BitString r → ℕ
  | 0, _ => 0
  | r+1, x => (x 0).toNat + 2*value r (lowerBits x)

theorem value_cons (x : BitString r) (b : Bool) :
    value (r+1) (Fin.cons b x) = b.toNat + 2*value r x := by
  rw [value,Fin.cons_zero]
  have ht : lowerBits (Fin.cons b x) = x := funext fun i => by simp [lowerBits]
  rw [ht]

theorem value_complement (x : BitString r) :
    value r x + value r (mirror x) + 1 = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [value,value,pow_succ]
    specialize ih (lowerBits x)
    rw [show mirror x 0 = !(x 0) by rfl,show lowerBits (mirror x) = mirror (lowerBits x) by rfl]
    cases x 0 <;> simp only [Bool.toNat_false,Bool.toNat_true,Bool.not_false,Bool.not_true] <;> omega

theorem value_mono (r : ℕ) : Monotone (value r) := by
  induction r with
  | zero => exact fun _ _ _ => le_rfl
  | succ r ih =>
    intro x y h
    rw [value,value]
    apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (ih (show lowerBits x ≤ lowerBits y from
      fun i => h i.succ)))
    have ht := Bool.le_iff_imp.mp (h 0)
    cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at ht ⊢

theorem value_inj (r : ℕ) : Function.Injective (value r) := by
  induction r with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ r ih =>
    intro x y h
    rw [value,value] at h
    have he : x 0 = y 0 ∧ value r (lowerBits x) = value r (lowerBits y) := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at h ⊢ <;> omega
    funext i
    induction i using Fin.cases with
    | zero => exact he.1
    | succ i => exact congrFun (ih he.2) i

theorem value_range {t : ℕ} (ht : t < 2^r) : ∃ x, value r x = t := by
  induction r generalizing t with
  | zero =>
    rw [pow_zero] at ht
    exact ⟨fun _ => false,by rw [value]; omega⟩
  | succ r ih =>
    rw [pow_succ] at ht
    obtain ⟨x,hx⟩ := ih (show t/2 < 2^r by omega)
    refine ⟨Fin.cons (decide (t%2 = 1)) x,?_⟩
    rw [value_cons,hx]
    by_cases he : t%2 = 1 <;> simp [he] <;> omega

end QGCT.Gap.Slices.Lift
