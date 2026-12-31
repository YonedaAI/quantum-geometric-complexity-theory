module

public import QGCT.Gap.LocalBudget

/-!
# An unrestricted submodular price based on local sensitive sets

All weights are integer multiples of one eighth of a row. Negations
and constants are free for this price, so its full value can be
added to an independent NOT-only certificate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.LocalCoverage

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n b : ℕ} {f g : BooleanFunction n} {S T : Pool n}

def scale (n : ℕ) := 8*2^n
def total (S : Pool n) := ∑ x, localCount x S
def units (S : Pool n) :=
  (3*(region 2 S).card + (region 3 S).card)*2^n + 8*total S

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem units_mono : Monotone (units (n := n)) := by
  intro S T h
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (card_le_card (region_mono 2 h))) (card_le_card (region_mono 3 h))))
    (Nat.mul_le_mul_left _ (sum_le_sum (fun x _ => local_mono x h)))

@[simp] theorem units_inputs (n : ℕ) : units (inputs n) = 0 := by
  simp [units,total,region_free n (le_refl 2),region_free n (show 2 ≤ 3 by decide)]

theorem total_submod (S T : Pool n) :
    total (S ∪ T) + total (S ∩ T) ≤ total S + total T := by
  unfold total
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun x _ => local_submod x S T

theorem units_submod (S T : Pool n) :
    units (S ∪ T) + units (S ∩ T) ≤ units S + units T := by
  unfold units
  linarith only [Nat.mul_le_mul_right (2^n) (region_submod 2 S T),
    Nat.mul_le_mul_right (2^n) (region_submod 3 S T),total_submod S T]

theorem units_const (S : Pool n) (a : Bool) : units (insert (fun _ => a) S) ≤ units S :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (region_const 2 S a)) (region_const 3 S a)))
    (Nat.mul_le_mul_left _ (sum_le_sum (fun x _ => local_const x S a)))

theorem units_neg (hf : f ∈ S) : units (insert (fun x => !(f x)) S) ≤ units S :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (region_neg 2 hf)) (region_neg 3 hf)))
    (Nat.mul_le_mul_left _ (sum_le_sum (fun x _ => local_neg x hf)))

theorem Merge.total_step (M : Merge) (hf : f ∈ S) (hg : g ∈ S) :
    total (insert (M.gate f g) S) ≤ total S + jointRows M.stuck f g := by
  unfold total jointRows rows
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases he : ready M.stuck f x ∧ ready M.stuck g x <;>
    simpa [point,he] using M.local_step x hf hg

theorem Merge.units_step (M : Merge) (hf : f ∈ S) (hg : g ∈ S) :
    units (insert (M.gate f g) S) ≤ units S + scale n := by
  have hh (i : Fin n) : Uses (M.gate f g) i → Uses f i ∨ Uses g i := uses_binary M.op
  unfold units scale
  linarith only [Nat.mul_le_mul_right (2^n) (region_step 2 hf hg hh),
    Nat.mul_le_mul_right (2^n) (region_step 3 hf hg hh),M.total_step hf hg,budget M.stuck f g]

theorem binary_step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) :
    units (insert (applyGate o v) S) + notCost o * scale n ≤ units S + scale n := by
  cases o with
  | const a => simpa only [notCost_const,zero_mul,add_zero] using!
      (units_const S a).trans (Nat.le_add_right _ (scale n))
  | not =>
    rw [notCost_not,one_mul]
    exact Nat.add_le_add_right (units_neg (hv 0)) _
  | and =>
    rw [notCost_and,zero_mul,add_zero]
    exact Merge.meet.units_step (hv 0) (hv 1)
  | or =>
    rw [notCost_or,zero_mul,add_zero]
    exact Merge.join.units_step (hv 0) (hv 1)

def price (n : ℕ) : SubmodPrice n (scale n) where
  value := units
  mono := units_mono
  free := units_inputs n
  submod := units_submod
  step S o v hv := (Nat.le_add_right _ _).trans (binary_step S o v hv)

def joint {p : SubmodPrice n b} (hp : NotOnly p) : SubmodPrice n (scale n * b) where
  value S := units S * b + p.value S * scale n
  mono _ _ h := Nat.add_le_add (Nat.mul_le_mul_right _ (units_mono h))
    (Nat.mul_le_mul_right _ (p.mono h))
  free := by simp [p.free]
  submod S T := by
    linarith only [Nat.mul_le_mul_right b (units_submod S T),Nat.mul_le_mul_right (scale n)
      (p.submod S T)]
  step S o v hv := by
    linarith only [Nat.mul_le_mul_right b (binary_step S o v hv),
      Nat.mul_le_mul_right (scale n) (hp S o v hv)]

end QGCT.Gap.Slices.LocalCoverage
